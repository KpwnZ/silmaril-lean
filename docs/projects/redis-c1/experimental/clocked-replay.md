# Redis C1 Stage B2: clocked wire argv, unbatched replay, and clean EXEC

> **Landing status (draft documentation — Stage B2B not yet merged on `main`):**
> Stage B2 is split across two code pull requests plus one runtime-control
> regression:
>
> - **Stage B1 (merged on `main`):** [PR #6803](https://github.com/hiloopai/silmaril-lean/pull/6803)
>   (merge commit `5656e19e52c641bb889e93ceac810ae6294873ad`) — typed
>   `Data.ClockedStore` and key expiry, documented in
>   [experimental/clocked-store.md](clocked-store.md).
> - **Runtime controls (merged on `main`):** [PR #6809](https://github.com/hiloopai/silmaril-lean/pull/6809)
>   (merge commit `c97d35fcba8d17aa77c0847e0f99f28db63b561a`, head
>   `4ad0464727d28cd6fc134761169491e708d65dc3`) — standalone RESP2 probe
>   [`tests/servers/redis-data/probe_wire_clocked_exec.py`][probe-exec] on the
>   pinned Redis OSS 8.12.0 image.
> - **Stage B2A (merged on `main`):** [PR #6810](https://github.com/hiloopai/silmaril-lean/pull/6810)
>   (merge commit `265082ef458d6a6a9ed461bdfc1a820624200761`, PR head
>   `0109f03d6707d89e062b74ef03eba6be72754086`) — `ClockedArgv`,
>   `WireHistory.Clocked`, and `WireHistory.Clocked.Overlap`.
> - **Stage B2B (open PR — not merged, stacked on #6810):**
>   [PR #6813](https://github.com/hiloopai/silmaril-lean/pull/6813) (observed at
>   head `4219c70e16976c61286206fd88a8c4d3c967da75`, base
>   `codex/redis-clocked-wire-b2a`) — `WireExec.Clocked`.
>
> Stage B2A links below are repository-relative on `main`. Links to Stage B2B
> Lean/test modules point to the exact #6813 commit blobs above and remain
> pending until #6813 lands on `main`.

This experimental profile extends [Stage B1 (`Data.ClockedStore`)](clocked-store.md)
with byte-level argv decoding, framed unbatched client histories, and clean
`MULTI`/`EXEC` transaction replay for Redis OSS **8.12.0 GA**, pinned at source
commit [`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`][server] and `linux/amd64`
runtime image digest
`sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5` in
[reference.json](../reference.json). It is purely additive: the existing
clock-free `Data.Store`, `WireHistory.SortedAdd`, `WireExec.SortedAdd`, and
standalone stream/HyperLogLog shards remain unchanged.

## Bounded command inventory and layer separation

Do **not** combine counts across the semantic (`Data.ClockedStore`), raw argv
(`ClockedArgv`), unclocked wire (`WireHistory.*` / `WireExec.*`), and clocked
wire (`WireHistory.Clocked` / `WireExec.Clocked`) layers, and do not read any
layer count as implying complete Redis semantics or option coverage for those
command names.

| Layer | Module(s) | Admitted names / scope | Relationship to other layers |
| --- | --- | --- | --- |
| Stage B1 typed clocked store (on `main`) | `Data.ClockedStore` ([Defs][b1-defs], [Thms][b1-thms]) | **21** typed handler forms (9 expiry + 5 core + 3 foundation string range + 4 sorted-set) over all 7 `Data.Value` constructors | Reuses `Lifetime.Expiry`, `Data.step`, `Data.SortedSets.step`; one-way `embedLifetime` from legacy `Lifetime.Database` |
| Stage B2A clocked byte argv & unbatched wire history (PR #6810, on `main`) | `ClockedArgv` ([Defs][b2a-argv-defs], [Thms][b2a-argv-thms]), `WireHistory.Clocked` ([Defs][b2a-hist-defs], [Thms][b2a-hist-thms]) | **22** command names (the 21 B1 handlers + deprecated alias `SUBSTR` mapped to `GETRANGE`) across 5 argv routes | Whole-token ASCII command folding; opaque byte keys/members/values; inline + positive RESP2 framing via `Wire.FrameAt` |
| Stage B2A → Foundation deadline-free wire projection (PR #6810, on `main`) | `WireHistory.Clocked.Overlap` ([Defs][b2a-ov-defs], [Thms][b2a-ov-thms]) | **8** shared `Data.Command` forms: plain `GET`, plain `SET`, variadic `DEL`/`LPUSH`, scalar `LPOP`, `APPEND`, `GETRANGE`, `SETRANGE` | Requires admission in both profiles, same scheduled calls/replies, and persistent initial store (`Database.ofStore`). **`SUBSTR` is outside this projection** (see below), as are all 9 expiry and 4 sorted-set forms |
| Stage B2B clocked clean `MULTI`/`EXEC` (PR #6813, unmerged) | `WireExec.Clocked` ([Defs][b2b-defs], [Thms][b2b-thms]) | The **22** B2A command names + `MULTI` and `EXEC` framing controls (**24** outer framed names) | At most one transaction per client log (empty or non-empty FIFO). `wireReplay_project` expands `EXEC` into a B2A typed replay; `wireReplay_foundation` projects the 8-command persistent Foundation fragment |

### Route-by-route B2A argv breakdown

`ClockedArgv.route` ([Defs][b2a-argv-defs]) dispatches on whole-token ASCII
folding (`foldName`) across five routes:

1. **`.expiry` (`Lifetime.Expiry.parse` — 14 names):**
   - **9 expiry commands:** `EXPIRE`, `EXPIREAT`, `PEXPIRE`, `PEXPIREAT` (with
     raw argument and option tails validated by the B1 handler), `TTL`, `PTTL`,
     `EXPIRETIME`, `PEXPIRETIME`, `PERSIST`.
   - **5 legacy core commands (`Syntax.Parses`):** plain `GET`, plain `SET`,
     variadic `DEL`, variadic `LPUSH`, scalar `LPOP`.
2. **`.foundation` (`FoundationArgv.decode` via `foundationArgv` — 4 names):**
   `APPEND`, `GETRANGE`, `SETRANGE`, and `SUBSTR`.
   - **The `SUBSTR` nuance:** Pinned Redis 8.12.0 registers `SUBSTR` as a
     deprecated alias sharing `getrangeCommand` and the same required arity
     ([`src/commands/substr.json`][substr-json]). `ClockedArgv.foundationArgv`
     normalizes `SUBSTR` to `GETRANGE` before delegating to `FoundationArgv`.
     Because the unclocked `WireHistory.Foundation` profile routes `SUBSTR`
     through `Strings` rather than `Data.Command`, `SUBSTR` is admitted by both
     decoders on common inputs but sits **outside** the already-proved
     `Foundation` `Data.Command` projection (`FoundationCall`,
     `foundation_wireReplay`, `wireReplay_foundation`).
3. **`.scores` (`SortedSetArgv.Scores.decode` — 2 names):** `ZSCORE` and
   variadic `ZMSCORE`.
4. **`.count` (`SortedSetArgv.Count.decode` — 1 name):** `ZCOUNT` restricted to
   exact integers and signed infinity spellings (`-inf`, `+inf`, `inf`),
   including open endpoints `(`.
5. **`.removal` (`SortedSetArgv.decode` — 1 name):** variadic `ZREM`.

**Excluded command forms (admission failure, no replay observation):** `SET`
options (`EX`, `PX`, `EXAT`, `PXAT`, `KEEPTTL`, `NX`, `XX`, `GET`, `IFDEQ`,
`IFDNE`), `GETEX`, `SETEX`, `PSETEX`, `UNLINK`, counted `LPOP`, `COPY`,
`RENAME`, malformed range integers, broader floating-point `ZCOUNT` bounds,
wrong arities, unknown names, empty inline frames, `DISCARD`, `WATCH`, and
`UNWATCH`.

## State model, clock, visibility, and equality cuts

Stage B2 inherits the Stage B1 `Data.ClockedStore.Database` state model
([clocked-store.md](clocked-store.md)):

- **Retained vs. visible state:** `db.entries : Key → Option Entry` (`db.store`,
  `db.deadline`) holds all retained values across all seven `Data.Value`
  constructors, including overdue keys not yet visited by lookup or active
  sampling. `db.visible` and `db.logicalStore` filter pointwise by
  `!Lifetime.deadlineExpired entry.deadline .lookup db.now`.
- **Three deadline-equality cuts at `deadline == now`:**
  - *Passive lookup* ([`keyIsExpired` / `expireIfNeeded`][db-c-passive]):
    strict `deadline < now` — key remains visible at equality (`TTL`/`PTTL = 0`).
  - *Active sampling* ([`activeExpireCycleTryExpire`][expire-c-active]):
    inclusive `deadline ≤ now` — `Database.sample` removes the key at equality.
  - *Accepted immediate setter* ([`expireGenericCommand` / `checkAlreadyExpired`][expire-c-setter]):
    inclusive `when ≤ now` — deletes immediately and replies `1` once lookup and
    guards pass.
- **Modeled monotone time and explicit samples:**
  - The global clock is a single nonnegative signed-64-bit millisecond snapshot
    `Millis := { n : Nat // n ≤ 9223372036854775807 }`.
  - Outer schedules interleave client frames with explicit
    `Event.advance now` (requiring `db.now.val ≤ now.val`, proved monotone by
    `atomic_mono`; performs no key cleanup) and reply-free `Event.sample key`
    (runs `db.sample key` at the current snapshot with reply `none`).
  - Invocation/return positions in `ClientLog` constrain per-client program
    order (`SCOrder`) via `Trace.scSchedule?`; they do **not** measure wall
    clock time or constrain cross-client real-time precedence.

## Clean `MULTI`/`EXEC`: shared outer snapshot, validation, and error semantics

`WireExec.Clocked` ([Defs][b2b-defs], [Thms][b2b-thms]) models clean
single-database transactions over the B2A argv grammar:

- **Outer schedule and queue discipline:** Each `ClientLog` contains at most one
  transaction (`before`, `multi`, `queued`, `exec`, `after`), including empty
  `EXEC`. `MULTI` and `enqueue` (`QUEUED`) update only `Session.pending` and
  leave `db` unchanged. Only outer events can advance the clock or sample a key.
  The typed origins theorem `replay_exec_origins` is stated over an arbitrary
  initial `Session` and can therefore start with a supplied pending queue
  (`start.pending`), whereas the public framed runner (`runWire` / `wireReplay`)
  always starts from an empty queue map (`Session.start db`).
- **Shared outer cached snapshot across FIFO slots:** When `EXEC` runs,
  `BatchReplay` / `runBatch` executes every queued invocation in arrival FIFO
  order against `EXEC`'s own entry snapshot `mid.db.now`, threading the full
  retained database from each slot to the next. `batch_snapshot` and
  `replay_exec_origins` prove that every slot's post-state and the post-`EXEC`
  database keep `mid.db.now` unchanged. (Interpreting finite batches in Redis C
  also assumes the queued command count is representable in Redis's C
  transaction state `multiState.count`, which is a model-side representability
  premise rather than an ingress or C refinement claim.)
  - Pinned Redis 8.12.0 acquires `commandTimeSnapshot` once on outer dispatch
    and preserves that cached clock across nested `call()` invocations inside
    `execCommand`'s FIFO loop ([clock acquisition and nested execution units][server-c-clock],
    [`EXEC` abort and loop][multi-c-exec], [`TIME` handler][server-c-time]).
- **Queued vs. handler validation:**
  - *Dispatch-time rejection (excluded from clean replay):* Pinned Redis checks
    command existence and arity before queueing ([dispatch and arity][server-c-arity],
    [queue and call paths][server-c-queue]). A wrong-arity command (such as
    `GET` with no key or wrong-arity `PEXPIRE`) errors immediately, marks the
    queue dirty, and causes `EXEC` to return `EXECABORT` without applying queued
    writes. In the clean Lean model, any frame or `ClockedArgv` admission
    failure ends clean replay (no observation).
  - *Handler-time validation (admitted inside `EXEC`):* A valid-arity command
    with an invalid handler operand (such as `PEXPIRE key bad`, whose integer
    operand is parsed inside [`expireGenericCommand`][expire-c-parse], or
    `WRONGTYPE`, `GETRANGE`/`SETRANGE` int64/offset/growth errors, or setter
    option/overflow errors) receives `QUEUED` at enqueue time and produces its
    exact typed logical error reply in its original FIFO slot at `EXEC`.
- **No rollback; passive cleanup may alter retained state on error:**
  - `EXEC` never rolls back earlier or later FIFO slots when a slot returns a
    handler error.
  - A handler error that occurs *after* passive lookup (for example `SETRANGE`
    `stringTooLarge` on a retained overdue key) still erases that overdue key
    from the retained database (`db.entries`), whereas a pre-lookup error
    (such as negative `SETRANGE` offset or setter option/integer/overflow
    failure) leaves retained overdue entries untouched.

## Model bounds, pinned ingress gates, rounding caveat, and logical replies

### Pure grammar vs. pinned Redis 8.12.0 ingress gates

The pure frame and argv predicates (`Wire.FrameAt`, `ClockedArgv.Fits`,
`ClockedArgv.Parses`) describe complete buffered requests bounded by
`argv.length ≤ Resp.maxArgumentCount`, `arg.length ≤ limits.maxBulkLen`, and
valid `Data.Limits` (`1 MiB ≤ maxBulkLen < 2^63`). A replay claim about live
Redis additionally assumes Redis's ingress path actually admitted each frame:

- **Bulk payload limit:** Must fit both `proto-max-bulk-len` and `LONG_MAX - 2`
  because the pinned positive RESP2 reader adds the two CRLF bytes in signed
  arithmetic even though the setting can reach `LONG_MAX`
  ([bulk setting][config-c-bulk], [bulk reader][net-c-bulk]).
- **Argument count and accounting:** The multibulk header caps `argc` at
  `INT_MAX`, initially allocates up to 1024 argv pointers and doubles with
  guarded capacity bounded by the original count
  ([count & allocation][net-c-argc], [capacity growth][net-c-grow]). The
  separate signed `argc * 2` ingress accounting requires `argc ≤ INT_MAX / 2`
  for defined signed C arithmetic ([ingress accounting][net-c-acct]).
- **Query-buffer receive gate:** Before parsing new input, Redis checks
  buffered bytes plus queued argument bytes against `client-query-buffer-limit`
  ([setting][config-c-qbuf], [receive gate][net-c-qbuf]). Queued argument bytes
  are zero in unbatched B2A and nonzero while a transaction is open in B2B.
  TCP fragmentation, pipeline buffering, backpressure, eviction, and allocator
  failures are outside the pure predicates.
  - *Finite ingress counterexample (reported on PR #6810):* With
    `proto-max-bulk-len` and `client-query-buffer-limit` both set to `1 MiB` on
    pinned Redis 8.12.0, a RESP2 `SET` with a `1 MiB - 2` byte payload
    succeeded, while a second `SET` with a `1 MiB` payload satisfied the pure
    frame/argv bounds yet caused Redis to disconnect the client, count one
    query-buffer-limit disconnection, and retain the previous value.

### `TTL` and `EXPIRETIME` signed `+500` rounding caveat

Lean's `Lifetime.Expiry.roundSeconds m = (m + 500) / 1000` is total over
mathematical `Nat`. Pinned Redis C computes `(ms + 500) / 1000` in signed
`long long` (`int64_t`) on nonnegative remaining/absolute milliseconds
([`ttlGenericCommand`][expire-c-round]):

- Agreement with pinned Redis C on a live key with a deadline requires:
  - **`TTL`:** remaining milliseconds `deadline - now ≤ INT64_MAX - 500`
  - **`EXPIRETIME`:** absolute deadline `deadline ≤ INT64_MAX - 500`
  - **`PTTL` and `PEXPIRETIME`:** return milliseconds directly without adding `500`.
- Stage B2B makes this extra runtime premise explicit via
  `WireExec.Clocked.RoundingSafe` and `RoundingSafeTrace` ([Defs][b2b-defs]) at
  every handler's own entry state, including inside `EXEC`.

### Logical replies, not byte serialization

Both B2A and B2B observe typed logical replies (`Data.ClockedStore.Response`,
`WireExec.FrameReply`, including nested `EXEC` reply arrays and typed handler
errors) and retained/visible `Database` states. RESP2/RESP3 response wire byte
serialization (including `d2string`/`fpconv_dtoa` decimal score formatting) is
outside Stage B2.

## Verification ledger (strictly separated by evidence class)

### 1. Lean theorems, kernel checks, and axiom audits (Stage B2A on `main`; Stage B2B on open PR #6813)

- **Stage B2A ([PR #6810](https://github.com/hiloopai/silmaril-lean/pull/6810), merged on `main` at `265082ef458d6a6a9ed461bdfc1a820624200761`, PR head `0109f03d6707d89e062b74ef03eba6be72754086`):**
  - `ClockedArgv.Thms` ([source][b2a-argv-thms], proof [`ClockedArgv/Decoder.lean`][b2a-argv-proof]):
    `decode_iff`, `core_parses`, `setter_parses`, `query_parses`,
    `persist_parses`.
  - `WireHistory.Clocked.Thms` ([source][b2a-hist-thms], proof [`WireHistory/Clocked/Replay.lean`][b2a-hist-proof]):
    `decodeFrame_iff`, `decodeFrame_parses_iff`, `decodeLog_iff`, `runStep_iff`,
    `atomic_mono`, `run_iff`, `replay_append`, `replay_events`,
    `interleave_iff`, `runWire_iff`, `wireReplay_unique`, `wireReplay_order`,
    `wireReplay_ids`.
  - `WireHistory.Clocked.Overlap.Thms` ([source][b2a-ov-thms], proof [`WireHistory/Clocked/Overlap/Foundation.lean`][b2a-ov-proof]):
    `step_foundation`, `replay_foundation`, `foundation_wireReplay`.
  - Kernel checks: [`WireHistory/Clocked/Checks.lean`][b2a-checks].
  - Axiom audit: [`tests/servers/redis-data/WireClockedAxioms.lean`][b2a-axioms]
    (16 audited theorems; PR #6810 reports only `propext`, `Classical.choice`,
    `Quot.sound`).
- **Stage B2B ([PR #6813](https://github.com/hiloopai/silmaril-lean/pull/6813), head `4219c70e16976c61286206fd88a8c4d3c967da75` — unmerged):**
  - `WireExec.Clocked.Thms` ([source][b2b-thms], proof [`WireExec/Clocked/Replay.lean`][b2b-proof]):
    all 14 public theorems — `decodeClient_iff`, `decoded_fifo_slots`,
    `decodeHistory_iff`, `runBatch_iff`, `batch_origins`, `batch_snapshot`,
    `runStep_iff`, `run_iff`, `replay_append`, `replay_exec_origins`,
    `runWire_iff`, `wireReplay_order`, `wireReplay_project`,
    `wireReplay_foundation`.
  - Kernel checks: [`WireExec/Clocked/Checks.lean`][b2b-checks].
  - Axiom audit: [`tests/servers/redis-data/WireClockedExecAxioms.lean`][b2b-axioms]
    (all 14 public theorems; PR #6813 reports only `propext`,
    `Classical.choice`, `Quot.sound`).

### 2. Observed exact-head hosted CI jobs

Only actually observed GitHub Actions jobs at exact heads are listed below:

| PR | State | Observed head SHA | Observed hosted CI status |
| --- | --- | --- | --- |
| [#6809](https://github.com/hiloopai/silmaril-lean/pull/6809) | MERGED (`c97d35fcba8d17aa77c0847e0f99f28db63b561a`) | `4ad0464727d28cd6fc134761169491e708d65dc3` | `changes` `SUCCESS`, `helpers / helpers` `SUCCESS`, `CI` `SUCCESS`, `CI time budget / budget` `SUCCESS` (`lean`/`probes`/other language jobs `SKIPPED`) |
| [#6810](https://github.com/hiloopai/silmaril-lean/pull/6810) | MERGED (`265082ef458d6a6a9ed461bdfc1a820624200761`) | `0109f03d6707d89e062b74ef03eba6be72754086` | Run [`46653313480`](https://github.com/hiloopai/silmaril-lean/actions/runs/46653313480): `changes` `SUCCESS`, `helpers / helpers` `SUCCESS`, `lean / check on prove` `SUCCESS`, `CI` `SUCCESS`, `CI time budget / budget` `SUCCESS` (`probes` and other non-applicable jobs `SKIPPED`); `Devin Review` `SUCCESS` |
| [#6813](https://github.com/hiloopai/silmaril-lean/pull/6813) | OPEN (unmerged, stacked on `codex/redis-clocked-wire-b2a`) | `4219c70e16976c61286206fd88a8c4d3c967da75` | Stacked run [`46653742884`](https://github.com/hiloopai/silmaril-lean/actions/runs/46653742884) (against base `codex/redis-clocked-wire-b2a`, **not** a final `main`-target run): `changes` `SUCCESS`, `helpers / helpers` `SUCCESS`, `lean / check on prove` `SUCCESS`, `CI` `SUCCESS`, `CI time budget / budget` `SUCCESS` (`probes` `SKIPPED`); `Devin Review` `SUCCESS`. Final `main`-target CI and merge pending |

### 3. Pinned Redis OSS 8.12.0 runtime comparisons (finite empirical checks)

All three runtime scripts target the pinned `linux/amd64` Redis OSS 8.12.0
image (`sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5`)
over isolated Unix sockets with one DB and no persistence:

- **B2A differential (`check_wire_clocked.py` + `WireClockedDifferential.lean`,
  PR #6810):**
  - *Exact comparisons:* 30 framed replies and retained snapshots (`DBSIZE`,
    per-key values, `PEXPIRETIME`) where clock-insensitive.
  - *Bracketed comparisons:* Separate `TIME` brackets for relative
    `EXPIRE`/`PEXPIRE` deadlines and `TTL`/`PTTL` queries, plus overdue
    retention.
- **B2B differential (`check_wire_clocked_exec.py` +
  `WireClockedExecDifferential.lean`, PR #6813):**
  - Disables background expiry (`DEBUG SET-ACTIVE-EXPIRE 0`) on the disposable
    container so `DBSIZE` observes retained overdue keys before `EXEC`.
  - *Bracketed calibration + exact comparison:* 21 outer frames and 17 FIFO
    replies. The first absolute deadline inside `EXEC` calibrates `EXEC`'s
    snapshot within a `TIME` bracket; the second setter's deadline, in-batch
    `TTL`/`PTTL`, logical replies, observable values/deadlines, and `DBSIZE`
    counts match the Lean fixture exactly.
- **Standalone source-linked runtime controls (`probe_wire_clocked_exec.py`,
  PR #6809 on `main`, no Lean oracle):**
  - *Ordinary probe (`--enable-debug-command no`):* 19 clean FIFO slots
    (including nested `[None, None]` from `ZMSCORE`, `WRONGTYPE`, 499/500 ms
    `TTL` rounding boundary, `EXPIRETIME` at `INT64_MAX - 500` returning
    `9223372036854775`, `PEXPIRE 0` immediate setter equality), intervening
    peer write visible at `EXEC`, valid-arity `PEXPIRE late-key bad` returning
    `QUEUED` then an in-slot handler error, and an excluded dirty-queue control
    where wrong-arity `GET` errors at dispatch and causes `EXECABORT` with no
    queued writes applied.
  - *Separate local-only `DEBUG SLEEP` / `TIME` control
    (`--enable-debug-command local`):* Places a 1-second `DEBUG SLEEP 1`
    between two `PEXPIRE` setters inside `EXEC` with a first-slot `TIME`
    reading the cached clock. Both setters produce identical deadlines, and a
    500 ms short key still returns `PTTL 500` after the 1-second sleep inside
    `EXEC`. A standalone delay control outside `EXEC` produces deadlines
    separated by `≥ 900 ms`. On the fresh control instance, a bounded poll
    observes `DBSIZE` ([`src/db.c#L2297-L2299`][db-c-dbsize]) falling from 4 to
    2 with `expired_keys_active:2` in `INFO stats` (an empirical observation,
    not a scan-order or expiry-latency bound).
  - Passive vs. active same-millisecond equality is covered by pinned source
    and Stage B1/B2 Lean fixtures rather than raced empirically on a live clock.

### 4. Static reconciliation

The 14 reconciled clock-free sequential shards in
[reconciliation.md](../reconciliation.md) and the standalone stream/HyperLogLog
ledgers/shards are untouched by Stage B2. Static layout and sequential
reconciliation checks (`scripts/check-layout.sh`,
`docs/projects/redis-c1/experimental/reconcile_sequential.py --ref HEAD`,
`test_reconcile_sequential.py`) remain applicable to the unchanged unclocked
baseline.

## Remaining gaps and future seams (unproved — roadmap only)

- **Generated `XADD` (`Data.Stream.Generated`, #6791) deferred:** Wiring
  auto-generated stream IDs (`XADD *`, `ms-*`) into the clocked store and wire
  replay is deferred pending explicit expiry/append semantics (how key
  deadlines interact with stream creation, empty-stream retention, and append
  paths) and shared ownership of the single `commandTimeSnapshot` clock between
  key expiry and stream ID generation.
- **Multi-database and session seam (Stage B3):** Lifting per-connection
  sessions onto `Data.ClockedStore` requires per-DB retained state
  (`DB0..DB(N-1)`) sharing **one global clock snapshot**, explicit sample
  routing `(db, key)`, and per-connection database selection (`SELECT`,
  `COPY ... DB`, `PING`, `ECHO`).
- **Explicit non-claims / exclusions:** Stage B2 does **not** model
  `WATCH`/`UNWATCH`, dirty queues / `EXECABORT` in the clean Lean model,
  `DISCARD`, replication (`PEXPIREAT` rewriting/propagation), transaction
  rollback, background expiry scheduling / scan policies / liveness, eviction
  or allocator OOM, or reply-byte serialization, and **no C refinement theorem
  is claimed**.
- **Future VM/SC and institutional room / game-semantics seam (no new proof
  claims):** `WireHistory.Clocked.Atomic` and `WireExec.Clocked.Atomic`
  (together with `Observation.execution` and `SCOrder` scheduling via
  `Trace.scSchedule?`) expose a typed atomic transition and replay seam. Future
  work can build an executable clocked VM (analogous to `Trace.run` /
  `Trace.Typed.run`), study real-time linearizability (`History.Linearization`)
  vs. `SCOrder` with explicit clock/sample events, or lift the clocked
  transition relation into the server institution room
  (`Silmaril.Servers.Redis.Institution`, `Servers.room`) and game-semantics LTS
  strategy layer (`Silmaril.Servers.Redis.Game`, `Games.LTS` / `Games.Strategy`).
  **None** of those VM, linearizability, room, or game bridges exist or are
  proved in Stage B2.

[server]: https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2
[substr-json]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/substr.json
[server-c-clock]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L1444-L1462
[server-c-arity]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4820-L4829
[server-c-queue]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5124-L5139
[server-c-time]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5615-L5619
[multi-c-exec]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L139-L246
[expire-c-active]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L29-L54
[expire-c-setter]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L668-L677
[expire-c-parse]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L742-L774
[expire-c-round]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L882-L904
[db-c-dbsize]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L2297-L2299
[db-c-passive]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L3079-L3088
[config-c-bulk]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/config.c#L4385
[config-c-qbuf]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/config.c#L4414
[net-c-argc]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3425-L3451
[net-c-bulk]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3510-L3557
[net-c-grow]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3559-L3564
[net-c-acct]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3599-L3604
[net-c-qbuf]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L4172-L4188
[b1-defs]: ../../../../Silmaril/Servers/Redis/Data/ClockedStore/Defs.lean
[b1-thms]: ../../../../Silmaril/Servers/Redis/Data/ClockedStore/Thms.lean
[probe-exec]: ../../../../tests/servers/redis-data/probe_wire_clocked_exec.py
[b2a-argv-defs]: ../../../../Silmaril/Servers/Redis/ClockedArgv/Defs.lean
[b2a-argv-thms]: ../../../../Silmaril/Servers/Redis/ClockedArgv/Thms.lean
[b2a-argv-proof]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedArgv/Decoder.lean
[b2a-hist-defs]: ../../../../Silmaril/Servers/Redis/WireHistory/Clocked/Defs.lean
[b2a-hist-thms]: ../../../../Silmaril/Servers/Redis/WireHistory/Clocked/Thms.lean
[b2a-hist-proof]: ../../../../Silmaril/Proofs/Servers/Redis/WireHistory/Clocked/Replay.lean
[b2a-checks]: ../../../../Silmaril/Servers/Redis/WireHistory/Clocked/Checks.lean
[b2a-ov-defs]: ../../../../Silmaril/Servers/Redis/WireHistory/Clocked/Overlap/Defs.lean
[b2a-ov-thms]: ../../../../Silmaril/Servers/Redis/WireHistory/Clocked/Overlap/Thms.lean
[b2a-ov-proof]: ../../../../Silmaril/Proofs/Servers/Redis/WireHistory/Clocked/Overlap/Foundation.lean
[b2a-axioms]: ../../../../tests/servers/redis-data/WireClockedAxioms.lean
[b2b-defs]: https://github.com/hiloopai/silmaril-lean/blob/4219c70e16976c61286206fd88a8c4d3c967da75/Silmaril/Servers/Redis/WireExec/Clocked/Defs.lean
[b2b-thms]: https://github.com/hiloopai/silmaril-lean/blob/4219c70e16976c61286206fd88a8c4d3c967da75/Silmaril/Servers/Redis/WireExec/Clocked/Thms.lean
[b2b-proof]: https://github.com/hiloopai/silmaril-lean/blob/4219c70e16976c61286206fd88a8c4d3c967da75/Silmaril/Proofs/Servers/Redis/WireExec/Clocked/Replay.lean
[b2b-checks]: https://github.com/hiloopai/silmaril-lean/blob/4219c70e16976c61286206fd88a8c4d3c967da75/Silmaril/Servers/Redis/WireExec/Clocked/Checks.lean
[b2b-axioms]: https://github.com/hiloopai/silmaril-lean/blob/4219c70e16976c61286206fd88a8c4d3c967da75/tests/servers/redis-data/WireClockedExecAxioms.lean
