# Redis C1 Stage B3: multi-database clocked sessions and framed clean EXEC

> **Landing status (merged on `main`):**
> Stage B3 is split across two code pull requests, both merged on `main`:
>
> - **Stage B3A — typed multi-DB clocked sessions (merged on `main`):**
>   [PR #6822](https://github.com/hiloopai/silmaril-lean/pull/6822)
>   (merge commit `4499a5c1e6bfdde482e8580fc5f2a75fcf1868e0`, PR head
>   `c3c7fd651ea1a2764e8326ff21f552a3f02a8a57`; `main` push CI green:
>   [`46666176944`](https://github.com/hiloopai/silmaril-lean/actions/runs/46666176944))
>   — `ClockedSession` and `ClockedSession.Overlap`, plus the pinned runtime
>   probe and 76-request evidence transcript.
> - **Stage B3B — framed session replay and clean clocked `EXEC` (merged on `main`):**
>   [PR #6825](https://github.com/hiloopai/silmaril-lean/pull/6825)
>   (merge commit `3612742083b2811277227069d2cb85504f44a457`, PR head
>   `f952e2ac4ad41cb85e04723b7c37f7ec5757fc71`; PR head CI green:
>   [`46668992210`](https://github.com/hiloopai/silmaril-lean/actions/runs/46668992210);
>   `main` push CI green on rerun:
>   [`46671327893` attempt 2](https://github.com/hiloopai/silmaril-lean/actions/runs/46671327893/attempts/2)
>   after [attempt 1](https://github.com/hiloopai/silmaril-lean/actions/runs/46671327893/attempts/1)
>   was superseded/cancelled by a newer `main` push)
>   — `ClockedSession.Wire`, shared framing helpers in `WireExec.Clocked`, and
>   the expanded probe scenario.

This experimental profile extends [Stage B1 (`Data.ClockedStore`)](clocked-store.md)
and [Stage B2 (`ClockedArgv` / `WireHistory.Clocked` / `WireExec.Clocked`)](clocked-replay.md)
to multi-database standalone-primary sessions with per-connection database
selection, explicit DB-targeted active samples, bounded inline/positive RESP2
framing, and clean `MULTI`/`EXEC` transaction replay. It targets Redis OSS
**8.12.0 GA**, pinned at source commit
[`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`][server] and `linux/amd64` runtime
image digest
`sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5` in
[reference.json](../reference.json). It is purely additive: the clock-free
sequential profile (`WireHistory.SortedAdd` / `WireExec.SortedAdd`), the 14
reconciled sequential shards, standalone stream/HyperLogLog ledgers, and B2's
existing theorem statements remain unchanged.

## Layer separation and admitted scope

Do **not** combine counts across the typed semantic (`ClockedSession`), framed
wire (`ClockedSession.Wire`), B2 single-DB, and clock-free `WireHistory`/`WireExec`
layers, and do not read any layer count as complete Redis command or option
coverage.

| Layer | Module(s) | Scope | Relationship to prior layers |
| --- | --- | --- | --- |
| Stage B3A typed multi-DB clocked session (#6822) | `ClockedSession` ([Defs][b3a-defs], [Thms][b3a-thms]) | `Session.Command Data.ClockedStore.Command` (`SELECT` on signed-32 index, `PING`, `ECHO`, plus the 21 B1 typed handlers) over finite configured DBs | Reuses `Session.ServerState` and `Data.ClockedStore.step`; one global millisecond snapshot across all DBs |
| Stage B3A exact B2A & legacy Session overlap (#6822) | `ClockedSession.Overlap` ([Defs][b3a-ov-defs], [Thms][b3a-ov-thms]) | (1) Single-DB0 exact B2A replay (`run_b2`, `run_of_b2_replay`); (2) persistent multi-DB legacy `Session` replay (`command_ofSession`, `run_legacy`) | Embeds full B2 retained DB0 (with arbitrary deadlines) and B2B's projected B2A handler tape; embeds persistent `Session.ServerState Store` under arbitrary monotone advances and explicit samples |
| Stage B3B framed session replay & clean `EXEC` (#6825) | `ClockedSession.Wire` ([Defs][b3b-defs], [Thms][b3b-thms]) | B2's **22** clocked data names (21 B1 handlers + `SUBSTR` → `GETRANGE`) + `SELECT`, `PING`, `ECHO` (**25** handler names) + `MULTI`/`EXEC` controls (**27** outer framed names) | Reuses B2 inline/positive RESP2 framing (`WireExec.Clocked.decodeHistoryWith`), `ClockedArgv`, `SessionTransaction.Command`/`Reply`, and `Trace.scSchedule?` |

## State model, clock, expiry cutoffs, samples, and invariants

`ClockedSession.Server` ([Defs][b3a-defs]) pairs one global millisecond snapshot
with a multi-database session state:

```lean
structure Server where
  now : Lifetime.Millis
  session : Session.ServerState (Key → Option Data.ClockedStore.Entry)
```

- **One global supplied time and one `EXEC`-entry snapshot:**
  - `s.now : Lifetime.Millis` (`n : Nat` with `n ≤ 9223372036854775807`) is shared
    across every configured database.
  - Outer `Event.advance now` requires `s.now.val ≤ now.val` (decreasing
    advances are rejected with `none`), updates only `s.now`, emits no client
    reply (`none`), and leaves all retained entries in all DBs intact.
  - Inside `EXEC`, every FIFO slot executes at `EXEC`'s own entry snapshot
    `mid.server.now` (`batch_snapshot`, `wireReplay_exec`), matching pinned
    Redis 8.12.0's outer `commandTimeSnapshot` acquisition
    ([snapshot acquisition][server-c-clock], [`EXEC` loop][multi-c-exec]).
- **Connection-local selection and DB-local retained entries:**
  - `s.session.connections conn` tracks each connection's selected DB index;
    `s.session.databases db` maps each configured DB to its retained
    `Entries := Key → Option Entry` across all seven `Data.Value` constructors.
  - `Server.database s db` reconstructs a B1 `Data.ClockedStore.Database` at
    `s.now`, exposing both retained (`store`) and lookup-visible
    (`logicalStore`) views.
  - `command_other_database` and `command_other_connection` prove that a
    request touches at most the issuing connection and its selected DB.
    `command_data` proves exact B1 `Data.ClockedStore.step` dispatch on a
    present selected DB while preserving all selections.
    `command_select_databases` and `command_select_error` prove that `SELECT`
    never modifies any DB and a failed typed `SELECT` leaves `Server` intact.
- **Passive equality versus immediate/active expiry:**
  - Retained entries keep overdue keys until visited.
  - *Passive lookup* uses strict `deadline < now` (a key at `deadline == now`
    remains visible with `TTL`/`PTTL = 0`).
  - *Active sampling* (`Server.sample`) and *accepted immediate expiry
    assignment* use inclusive `deadline ≤ now` (removing the key at equality).
- **Explicit `(db, key)` samples:**
  - `Event.sample db key` runs `Server.sample s db key` with reply `none`.
  - `sample_database` and `sample_other_database` prove that sampling applies
    `Database.sample key` strictly to `db` and leaves every other DB intact; a
    missing DB is a no-op.
- **Initialized invariants:**
  - `Server.init now dbCount entries` (default `Server.empty now`: 16 empty
    DBs) initializes every connection in DB0 (`init_connection`).
  - `init_wellFormed` establishes `Server.WellFormed` whenever
    `0 < count ≤ 2147483647`.
  - From any `WellFormed` state, `command_ne_missingStore` rules out
    `.error (.missingStore db)`, and `runStep_preserves` / `run_preserves`
    preserve `WellFormed` and clock monotonicity (`s.now.val ≤ next.now.val`).

## Exact overlaps: DB0 B2A/B2B replay and persistent legacy `Session`

`ClockedSession.Overlap` ([Defs][b3a-ov-defs], [Thms][b3a-ov-thms]) connects
Stage B3 to both Stage B2 and the legacy clock-free `Session` model:

- **DB0 exact B2A replay and B2B projected handler tape:**
  - `Overlap.ofB2 db := Server.init db.now 1 db.entries` installs B2's complete
    retained database (including arbitrary deadlines and overdue entries) in
    DB0 with every connection selecting DB0.
  - `Overlap.run_b2` proves exact agreement with `WireHistory.Clocked.run` on
    lifted B2A tapes (data calls, global advances, and DB0 samples), preserving
    every invocation, logical reply, snapshot, and retained post-state — and
    rejecting the exact same decreasing advances.
  - `Overlap.run_of_b2_replay` lifts any `WireHistory.Clocked.Replay` witness,
    including handler tapes produced by B2B's `EXEC`-to-B2A projection
    (`WireExec.Clocked.wireReplay_project`). Transaction administration itself
    stays outside the projected B2A tape.
- **Persistent initial-entry legacy `Session` overlap:**
  - `Overlap.ofSession now s` embeds a legacy `Session.ServerState Store` with
    persistent (no-deadline) entries, preserving every connection's selection
    and the exact domain of `s.databases`.
  - `Overlap.command_ofSession` and `Overlap.run_legacy` prove that for any
    `ClockOrdered` tape of typed `SELECT`, `PING`, `ECHO`, and legacy core data
    commands with arbitrarily interleaved monotone advances and `(db, key)`
    samples, erasing environment events agrees with `Session.run` on client
    occurrence IDs (`clientReplies`), logical replies, every connection's
    selection, and the final retained store map.

## Framed replay, SC scheduling, clean `EXEC`, and failure policy

`ClockedSession.Wire` ([Defs][b3b-defs], [Thms][b3b-thms]) lifts bounded framing
and clean `MULTI`/`EXEC` onto `ClockedSession.Server`:

- **Checked bounded framing:**
  - Reuses B2's inline and positive RESP2 frame decoders via
    `WireExec.decodeClientWithAt` and `WireExec.Clocked.decodeHistoryWith`
    (with shared framing theorems `decodeHistoryWith_iff` and `framed_slots`
    exported in `WireExec.Clocked.Thms` without altering B2 statements).
  - `decode_iff`, `decodeClient_iff`, `decodeHistory_iff`, and `tape_iff`
    characterize exact bounded admission, full frame consumption, and
    preservation of advance/sample positions.
- **Supplied SC scheduling, incoming IDs, and queue origins:**
  - A `Schedule := List (Event Nat)` supplies cross-client call indices for
    `Trace.scSchedule?` together with outer `advance` and `sample` positions;
    per-client frame slots constrain program order (`SCOrder`).
  - `wireReplay_order` proves that outer observations account for every framed
    invocation ID and slot metadata (including `MULTI`, `QUEUED`, and `EXEC`)
    in `SCOrder`.
  - `wireReplay_complete` proves completeness: every `SCOrder`-legal replay of
    framed calls with legal environment events has an executable `Schedule`
    preserving clock and sample placement.
  - `runStep_iff`, `run_iff`, `runWire_iff`, `runBatch_iff`, `batch_origins`,
    `replay_queue`, `replay_exec_origins`, and `wireReplay_exec` characterize
    exact logical replies (`FrameReply` / `HandlerReply`), full retained
    post-state after each FIFO slot and outer frame, and exact FIFO origin
    metadata (`slots.map ExecutedSlot.origin`).
- **Clean one completed transaction per connection and `SELECT` behavior:**
  - Each `ClientLog` holds unbatched frames or at most one completed clean
    `MULTI`/`EXEC` (including an empty FIFO), with unbatched frames allowed on
    either side.
  - `MULTI` and enqueue (`QUEUED`) update only `State.pending` and leave
    `Server` intact.
  - Correct-arity `SELECT` queues without changing the connection's selected
    DB; at `EXEC`, each slot runs on the issuing connection via `execute`
    (`execute_session`). A successful `SELECT` (`execute_select_ok`) updates
    the issuing connection's DB for all subsequent FIFO slots and persists
    after `EXEC`.
  - `EXEC` closes the issuing client's queue (`next.pending call.client = none`)
    and preserves the selections and open queues of all other clients
    (`batch_other_connection`, `wireReplay_exec`).
- **Exact handler-vs-dispatch failure policy:**
  - Pinned Redis 8.12.0 checks command existence and arity before queueing
    ([`select.json`][select-json], [arity check][server-c-arity],
    [queue dispatch][server-c-queue]), whereas `SELECT` operand parsing/range
    validation and `PING` excess-argument checking occur in the command
    handlers ([`SELECT` handler][db-c-select], [`PING` handler][server-c-ping]).
  - *Admitted handler errors (queued in `EXEC`, occupy their own FIFO reply
    slot, preserve selection, no rollback):*
    - `SELECT` with 1 operand that is a malformed integer
      (`.handlerError .invalidSelectInteger`), overflows signed 32-bit int
      (`.handlerError .selectIntegerOutOfRange`), or is a signed-32 index
      outside `[0, dbCount)` (`.session (.error .databaseOutOfRange)`).
    - `PING` with ≥ 2 arguments (`.handlerError .pingWrongArity`).
    - All B2 handler-time errors (e.g., `WRONGTYPE`, `PEXPIRE` invalid
      operand/options/overflow, `GETRANGE`/`SETRANGE` errors).
  - *Dispatch/admission exclusions (rejected by clean admission; no replay
    observation):*
    - Wrong-arity `SELECT` (≠ 1 operand: `.selectWrongArity`) and wrong-arity
      `ECHO` (≠ 1 operand: `.echoWrongArity`). On live Redis these fail at
      dispatch, mark the queue dirty, and cause `EXECABORT`.
    - Unsupported command names, `ClockedArgv.Fits` limit violations, malformed
      or trailing/incomplete frames, non-monotone clock advances, invalid
      schedule/order metadata, `WATCH`/`UNWATCH`, `DISCARD`, dirty queues /
      `EXECABORT`, subscribed clients, and cluster dispatch.

## Inherited B2 ingress/rounding premises and explicit non-claims

- **Ingress and queue-size premises:** Comparing framed replay to live Redis
  8.12.0 inherits all Stage B2 ingress assumptions ([clocked-replay.md](clocked-replay.md)):
  `proto-max-bulk-len` and `LONG_MAX - 2`, `argc ≤ INT_MAX / 2`,
  `client-query-buffer-limit` (counting buffered bytes plus queued argv bytes
  while a transaction is open), and a representable finite queue count
  (`multiState.count`).
- **Signed `+500` rounding premise:** `TTL` and `EXPIRETIME` agreement with
  pinned Redis C requires B2's `RoundingSafe` premise (`deadline - now ≤
  INT64_MAX - 500` for `TTL`; `deadline ≤ INT64_MAX - 500` for `EXPIRETIME`)
  at each handler's own entry database, including inside `EXEC`.
- **Explicit non-claims (outside Stage B3):**
  - `WATCH`/`UNWATCH`, `DISCARD`, and dirty-queue / `EXECABORT` semantics in
    the clean Lean model.
  - Cluster mode / slot routing / `ASKING`, subscribed Pub/Sub clients, and
    blocking clients.
  - Automatic active expiry scheduling (`activeExpireCycle` scan policy,
    budgets, and liveness) and eviction / allocator failures.
  - Cross-database commands (`COPY ... DB`, `MOVE`, `SWAPDB`, `FLUSHDB`,
    `FLUSHALL`) and deferred B1/B2 handlers (`SET` expiry flags, `GETEX`,
    `RENAME`, `Data.Stream.Generated`).
  - General RESP2/RESP3 wire reply serialization (replies are logical).
  - Refinement to the Redis C implementation (**no C refinement theorem is
    claimed**).

## Verification ledger (formal results vs. finite runtime probes)

### 1. Lean theorems, kernel checks, and axiom audits (on `main`)

- **Stage B3A ([PR #6822](https://github.com/hiloopai/silmaril-lean/pull/6822), merged `4499a5c1e6bfdde482e8580fc5f2a75fcf1868e0`):**
  - `ClockedSession.Thms` ([source][b3a-thms], proof [`ClockedSession/Basic.lean`][b3a-proof]):
    12 public theorems (`init_wellFormed`, `init_connection`,
    `command_ne_missingStore`, `command_other_database`,
    `command_other_connection`, `command_select_databases`,
    `command_select_error`, `command_data`, `sample_database`,
    `sample_other_database`, `runStep_preserves`, `run_preserves`).
  - `ClockedSession.Overlap.Thms` ([source][b3a-ov-thms], proof [`ClockedSession/Overlap/Replay.lean`][b3a-ov-proof]):
    4 public theorems (`run_b2`, `run_of_b2_replay`, `command_ofSession`,
    `run_legacy`).
  - Kernel checks: [`ClockedSession/Checks.lean`][b3a-checks].
  - Axiom audit: [`tests/servers/redis-data/ClockedSessionAxioms.lean`][b3a-axioms]
    (16 audited theorems; PR #6822 reports only `propext`, `Classical.choice`,
    `Quot.sound`).
- **Stage B3B ([PR #6825](https://github.com/hiloopai/silmaril-lean/pull/6825), merged `3612742083b2811277227069d2cb85504f44a457`):**
  - `ClockedSession.Wire.Thms` ([source][b3b-thms], proof [`ClockedSession/Wire/Replay.lean`][b3b-proof]):
    18 public theorems (`decode_iff`, `decodeClient_iff`, `decodeHistory_iff`,
    `tape_iff`, `execute_session`, `execute_select_ok`, `runBatch_iff`,
    `batch_origins`, `batch_snapshot`, `batch_other_connection`, `runStep_iff`,
    `run_iff`, `replay_queue`, `replay_exec_origins`, `runWire_iff`,
    `wireReplay_order`, `wireReplay_exec`, `wireReplay_complete`), plus 2
    shared framing theorems in `WireExec.Clocked.Thms`
    (`decodeHistoryWith_iff`, `framed_slots`).
  - Kernel checks: [`ClockedSession/Wire/Checks.lean`][b3b-checks] (covers the
    15 modeled slots of the pinned 18-slot `EXEC` scenario, two simultaneously
    open queues with `PING`/`ECHO`, clean rejection of wrong-arity `SELECT`,
    non-monotone advances, trailing bytes, limit violations, duplicate slot
    metadata, and DB-scoped active sampling at deadline equality).
  - Axiom audit: [`tests/servers/redis-data/ClockedSessionWireAxioms.lean`][b3b-axioms]
    (20 audited theorems; PR #6825 reports only `propext`, `Classical.choice`,
    `Quot.sound`).

### 2. Observed exact-head hosted CI runs

| PR | Merge commit on `main` | Observed PR head SHA | Observed hosted CI status |
| --- | --- | --- | --- |
| [#6822](https://github.com/hiloopai/silmaril-lean/pull/6822) | `4499a5c1e6bfdde482e8580fc5f2a75fcf1868e0` | `c3c7fd651ea1a2764e8326ff21f552a3f02a8a57` | PR run [`46664219818`](https://github.com/hiloopai/silmaril-lean/actions/runs/46664219818) green; `main` push run [`46666176944`](https://github.com/hiloopai/silmaril-lean/actions/runs/46666176944) green |
| [#6825](https://github.com/hiloopai/silmaril-lean/pull/6825) | `3612742083b2811277227069d2cb85504f44a457` | `f952e2ac4ad41cb85e04723b7c37f7ec5757fc71` | PR run [`46668992210`](https://github.com/hiloopai/silmaril-lean/actions/runs/46668992210): `changes`, `helpers / helpers`, `lean / check on prove`, `CI`, `CI time budget / budget` `SUCCESS` (`probes` and non-applicable jobs `SKIPPED`). `main` push run [`46671327893` attempt 2](https://github.com/hiloopai/silmaril-lean/actions/runs/46671327893/attempts/2) on exact `3612742083` passed (`changes`, `helpers / helpers`, `lean / check on prove`, `CI`, `CI time budget / budget` `SUCCESS`; non-applicable jobs `SKIPPED`), after [attempt 1](https://github.com/hiloopai/silmaril-lean/actions/runs/46671327893/attempts/1) was superseded/cancelled by a newer `main` push |

### 3. Pinned Redis OSS 8.12.0 runtime probe observations (empirical, separate from Lean proofs)

The runtime probe [`tests/servers/redis-data/probe_clocked_session.py`][probe-script]
targets the pinned `linux/amd64` Redis OSS 8.12.0 image
(`sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5`) over
a Unix socket with `--enable-debug-command local`, no persistence, and default
16 databases (`TIME`, `CLIENT`, and `DEBUG SLEEP` serve as runtime controls):

- **Committed 76-request transcript (from #6822):**
  [`tests/servers/redis-data/clocked-session-evidence/probe_clocked_session.jsonl`][probe-jsonl]
  (82 JSONL lines; 76 RESP2 requests) records the `session` and `exec_fifo`
  scenarios: fresh DB0 defaults, cross-client sharing and DB isolation, failed
  `SELECT` operands preserving DB1, independent per-DB absolute deadlines on
  the same key, and an 18-slot `EXEC` (where a peer saw DB0 while `SELECT 1`
  was queued, later slots routed to DB1, post-`EXEC` selection persisted on
  DB1, `TIME` returned the same cached instant before and after `DEBUG SLEEP 1`,
  two `600000 ms` relative setters in DB0 and DB1 produced identical deadline
  `1796134077864`, and a `500 ms` short key returned `PTTL 500` inside `EXEC`
  and `-2` afterward). Supporting identity artifacts:
  [`image_identity.txt`][probe-image] and [`source_identity.json`][probe-source]
  (SHA-256 hashes of 11 Redis source files matched byte-for-byte between source
  commit `215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2` and the official 8.12.0
  release archive).
- **Expanded 99-request script run (reported on #6825; transcript not committed):**
  #6825 added `interleaved_queues` (+23 requests) to
  [`probe_clocked_session.py`][probe-script], exercising two simultaneously
  open `MULTI` queues across clients A and B with `SELECT`, `PING` (0, 1, and
  2-arg error), and `ECHO` slot replies, plus an excluded dirty-queue control
  where wrong-arity `SELECT` errors at dispatch and causes `EXECABORT` with
  `excluded` unset. PR #6825 reported all 99 requests passing; the committed
  [`probe_clocked_session.jsonl`][probe-jsonl] remains the original 76-request
  transcript from #6822.

## Concrete next concurrency, VM, and transaction gaps (unproved roadmap)

- **Watched and dirty transactions:** Modeling `WATCH`/`UNWATCH`, `DISCARD`,
  dirty-queue `EXECABORT`, and how `WATCH` key-version invalidation interacts
  with passive lookup expiration and active `(db, key)` sampling across
  databases.
- **Executable clocked session VM and linearizability:** Building an executable
  VM over `ClockedSession.Wire.Atomic` (analogous to `Trace.run` /
  `Trace.Typed.run`), relating real-time linearizability
  (`History.Linearization`) to supplied `SCOrder` schedules with explicit
  clock/sample events, and lifting clocked multi-DB transitions into the
  server institution room (`Servers.room`) and game-semantics LTS layer
  (`Games.LTS` / `Games.Strategy`).
- **Cross-DB commands and deferred clocked handlers:** Wiring `COPY ... DB`,
  `MOVE`, `SWAPDB`, `FLUSHDB`/`FLUSHALL`, `SET` expiry options, `GETEX`,
  `RENAME`, and `Data.Stream.Generated` (`XADD *` / `ms-*` sharing
  `commandTimeSnapshot`).

[server]: https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2
[select-json]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/select.json
[server-c-clock]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L1444-L1462
[server-c-arity]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4820-L4829
[server-c-queue]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5124-L5137
[server-c-ping]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5589-L5608
[db-c-select]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L1602-L1622
[multi-c-exec]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L185-L259
[b3a-defs]: ../../../../Silmaril/Servers/Redis/ClockedSession/Defs.lean
[b3a-thms]: ../../../../Silmaril/Servers/Redis/ClockedSession/Thms.lean
[b3a-proof]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedSession/Basic.lean
[b3a-checks]: ../../../../Silmaril/Servers/Redis/ClockedSession/Checks.lean
[b3a-ov-defs]: ../../../../Silmaril/Servers/Redis/ClockedSession/Overlap/Defs.lean
[b3a-ov-thms]: ../../../../Silmaril/Servers/Redis/ClockedSession/Overlap/Thms.lean
[b3a-ov-proof]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedSession/Overlap/Replay.lean
[b3a-axioms]: ../../../../tests/servers/redis-data/ClockedSessionAxioms.lean
[b3b-defs]: ../../../../Silmaril/Servers/Redis/ClockedSession/Wire/Defs.lean
[b3b-thms]: ../../../../Silmaril/Servers/Redis/ClockedSession/Wire/Thms.lean
[b3b-proof]: ../../../../Silmaril/Proofs/Servers/Redis/ClockedSession/Wire/Replay.lean
[b3b-checks]: ../../../../Silmaril/Servers/Redis/ClockedSession/Wire/Checks.lean
[b3b-axioms]: ../../../../tests/servers/redis-data/ClockedSessionWireAxioms.lean
[probe-script]: ../../../../tests/servers/redis-data/probe_clocked_session.py
[probe-jsonl]: ../../../../tests/servers/redis-data/clocked-session-evidence/probe_clocked_session.jsonl
[probe-image]: ../../../../tests/servers/redis-data/clocked-session-evidence/image_identity.txt
[probe-source]: ../../../../tests/servers/redis-data/clocked-session-evidence/source_identity.json
