# Redis C1 Stage B1: typed clocked data store and key expiry

This experimental profile models a composable clocked `Data.Store` and key-level
expiry over Redis OSS **8.12.0 GA**, pinned at source commit
[`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`][server] and runtime image digest in
[reference.json](../reference.json) ([PR #6803](https://github.com/hiloopai/silmaril-lean/pull/6803)).
It lifts key deadlines from the legacy two-type `Lifetime.Database` (`string`,
`list`) onto all seven `Data.Value` constructors while keeping clock-free
`Data.Store` and `Data.SortedSets` handlers unchanged.

## State model, clock, and visibility

`Silmaril.Servers.Redis.Data.ClockedStore` ([Defs][defs], [Thms][thms],
[Checks][checks]) stores each optional deadline directly with its retained
value:

- **Seven value types:** `Entry` pairs any `Data.Value` (`string`, `list`,
  `hash`, `memberSet`, `sortedSet`, `array`, `stream`, including a retained
  empty stream) with `deadline : Option Millis`, where
  `Millis := { n : Nat // n ≤ 9223372036854775807 }` (`Lifetime.maxMillis`,
  nonnegative signed-64-bit Unix milliseconds). Every stored deadline belongs to
  a retained value (`deadline_has_value`).
- **Retained vs. logical state:** `Database` holds `now : Millis` and
  `entries : Key → Option Entry`.
  - `Database.store` and `Database.deadline` expose the **retained** values and
    deadlines, including overdue entries not yet visited by lookup or active
    sampling.
  - `Database.visible` filters `entries` pointwise by
    `!Lifetime.deadlineExpired entry.deadline .lookup db.now`;
    `Database.logicalStore` projects the lookup-visible values.
  - `Database.ofStore now store` embeds any deadline-free `Data.Store`.
- **Explicit clamped clock advances with no cleanup:** `Database.advance db now`
  sets `db.now` to `max db.now now` (`advance_now`, `advance_mono`) without
  visiting or deleting any keys (`advance_entries`).
- **Fixed per-command snapshot and frame:** Every client step in
  `ClockedStore.step` executes against one fixed snapshot `db.now` (`step_now`,
  matching Redis's [`commandTimeSnapshot`][snapshot]) and leaves every key
  outside `command.keys` unchanged in both value and deadline (`step_frame`).
- **Selected reply-free active samples, no global sweeps:**
  `Database.sample db key` (`db.cleanup .active key`) models one reply-free
  active expiration attempt on a supplied key at the current snapshot, leaving
  all other keys untouched (`sample_frame`). There is no global sweep, scan
  policy, cycle budget, or background scheduler.

## Pinned Redis 8.12.0 deadline-equality distinction

Redis OSS 8.12.0 uses three distinct comparisons at `deadline == now` across
lookup, active sampling, and expiry setters:

| Mechanism | Pinned Redis 8.12.0 symbol | Cutoff | Behavior at `deadline == now` | Lean theorem |
| --- | --- | --- | --- | --- |
| Passive lookup (`ExpiryCheck.lookup`) | [`keyIsExpired`][db-c] / [`expireIfNeeded`][db-c] | Strict `deadline < now` | Entry stays **visible**; `TTL`/`PTTL` return `0` | `lookup_at_deadline`, `lookup_past_deadline` |
| Active sampling (`ExpiryCheck.active`) | [`activeExpireCycleTryExpire`][expire-c] | Inclusive `deadline ≤ now` | Entry is **removed** by `Database.sample` | `sample_at_or_past_deadline` |
| Accepted immediate setter (`applyExpiry`) | [`expireGenericCommand`][expire-c] / [`checkAlreadyExpired`][expire-c] | Inclusive `when ≤ now` | After lookup visibility and guard pass, entry is **deleted immediately** and reply is `1` | `expiry_at_or_before_now`, `expiry_after_now` |

At exact equality `deadline == now`, interleaving `Database.sample` before a
client lookup changes the reply (for example `GET` returns bulk vs. null and
`PTTL` returns `0` vs. `-2`). When `now < when`, an accepted setter installs
the deadline and replies `1`, even if the proposed deadline equals the existing
one (`expiry_after_now`).

## Admitted operations and validation domain

### Nine expiry forms

All nine key-expiry commands reuse `Lifetime.Expiry` option parsing, numeric
parsing, unit conversion, guards, and rounding
([`Lifetime/Defs.lean`][lifetime-defs],
[`Lifetime/Expiry/Defs.lean`][expiry-defs]):

| Category | Redis forms | Lean `Operation` |
| --- | --- | --- |
| Setters (4) | `EXPIRE`, `EXPIREAT`, `PEXPIRE`, `PEXPIREAT` with optional `NX`/`XX`/`GT`/`LT` | `.setExpiry setter argument options` |
| Queries (4) | `TTL`, `PTTL`, `EXPIRETIME`, `PEXPIRETIME` | `.query query` |
| Removal (1) | `PERSIST` | `.persist` |

- **Options (`Lifetime.Expiry.parseOptions`):** Valid guard sets are `[]`
  (`unconditional`), `NX`, `XX`, `GT`, `LT`, `XX GT`, and `XX LT`. Options are
  scanned as ASCII case-insensitive C strings (bytes up to the first NUL
  `0x00`), in any order, with duplicate recognized options idempotent.
- **Pre-lookup validation order on setters:**
  1. Unknown option: the first unsupported C-string prefix returns
     `.error (.option (.unsupported bytes))` before compatibility checks.
  2. Compatibility: `NX` combined with any of `XX`/`GT`/`LT` returns
     `.nxConflict` (taking precedence over `GT`/`LT`); `GT` with `LT` returns
     `.comparisonConflict`.
  3. Integer parsing (`Lifetime.parseMilliseconds`, Redis [`string2ll`][util-c]):
     canonical `0` or optional `-` followed by a nonzero ASCII digit and ASCII
     digits, length `< 21`, fitting signed 64-bit `[-2^63, 2^63 - 1]`; otherwise
     `.error .integerOutOfRange`.
  4. Unit conversion (`Setter.milliseconds`): for `EXPIRE` and `EXPIREAT`,
     `1000 * argument` must fit `[-2^63, 2^63 - 1]`; otherwise
     `.error .invalidExpireTime`.
  5. Upper-bound check (`applyExpiry`): `when = setter.base db.now + ms` must
     satisfy `when.toNat ≤ maxMillis` (overflow past `INT64_MAX` returns
     `.error .invalidExpireTime` before lookup; negative `when` has
     `when.toNat = 0` and proceeds to lookup and guard).
- **Guard and assignment after lookup:** Lookup cleanup runs first; an absent
  key replies `0`. `NX` requires a persistent key (`deadline = none`); `XX`
  requires a volatile key (`deadline = some _`); `GT` and `LT` compare signed
  absolute `when` strictly against the existing deadline, treating a persistent
  key as `+∞` (so `GT` fails on persistent, standalone `LT` passes on
  persistent, `XX LT` requires volatile, and equal deadlines fail both `GT` and
  `LT`). A rejected guard replies `0` after lookup cleanup; an accepted guard
  deletes immediately if `when ≤ now` or stores `when` if `now < when`,
  replying `1`.
- **Queries (`queryExpiry`) and `PERSIST`:** Lookup cleanup runs first. Queries
  return `-2` (absent), `-1` (persistent), or remaining (`deadline - now`) /
  absolute (`deadline`) milliseconds. `TTL` and `EXPIRETIME` apply half-up
  rounding `roundSeconds m = (m + 500) / 1000`, matching the pinned Linux amd64
  unsigned-division upper edge (`INT64_MAX → 9223372036854776`). `PERSIST`
  clears the deadline and replies `1` on a visible volatile key, or replies `0`
  on an absent or persistent key (`persist_deadline`).

### Admitted data-handler subset and LP64 bounds

Clocked data handlers delegate directly to `Data.step limits`
([`Data/Defs.lean`][data-defs]) and `Data.SortedSets.step`
([`SortedSets/Defs.lean`][zset-defs]):

- **Single-key `ValueCommand` (7 forms):** Plain `GET`, plain `SET value`,
  variadic `LPUSH value more`, scalar `LPOP`, `APPEND suffix`,
  `GETRANGE start stop`, and `SETRANGE offset value`.
  - **LP64 bounds:** `GETRANGE` and `SETRANGE` carry mathematical `Int`
    operands validated by `Data.checkInteger` (`[-2^63, 2^63 - 1]` →
    `.invalidInteger`), and `SETRANGE` checks `0 ≤ offset`
    (`.offsetOutOfRange`). String growth in `APPEND` (on an existing string)
    and `SETRANGE` (for non-empty `value`, checking `offset.toNat + value.length`)
    enforces `Data.checkStringLength limits` (`maxBulkLen`, default `512 MiB`,
    valid range `1 MiB ≤ maxBulkLen < 2^63`, and `< 2^63` → `.stringTooLarge`).
- **Single-key `SortedCommand` (4 forms):** `ZSCORE member`, variadic
  `ZMSCORE member more`, `ZCOUNT lower upper`, and variadic `ZREM member more`.
  - **Exact sorted/LP64 bounds:** `ZCOUNT` takes already-admitted
    `SortedSets.ScoreBound` endpoints (`score : Score`, `exclusive : Bool`,
    including open/closed bounds and `±inf`); scores use binary64 observation
    modulo `-0.0`/`+0.0` normalization on admission. `ZREM`'s deletion count fits
    C `int` by the admitted argv size. `SortedSets.zrem_frame`
    ([`SortedSets/Thms.lean`][zset-thms]) provides the frame property for
    `step_frame`.
- **Multi-key `DEL key more`:** `deleteKeys` / `deleteVisit` processes
  `key :: more` in argument order against the state left by preceding visits.
  Both lazy expiry and explicit deletion erase the visited entry
  (`deleteKeys_entries`), and only a live entry under the lookup cutoff
  (`Database.visible`) increments the returned count (`deleteKeys_count`), so
  overdue entries and repeated keys are never counted as live deletions.

### Error timing, mutation, and deadline lifecycle

- **Errors before lookup:** When `ValueCommand.reachesLookup = false`
  (`GETRANGE` with out-of-range int64 `start`/`stop`; `SETRANGE` with
  out-of-range int64 `offset` or `offset < 0`), or when a setter fails option,
  integer, or overflow validation, the command returns its error without
  touching `db`, leaving any retained overdue entry intact
  (`stepValue_beforeLookup`).
- **Errors after lookup:** Commands that reach lookup perform
  `db.cleanup .lookup key` first. On an overdue key, lookup erases the stale
  entry before handler dispatch (for example `SETRANGE` `stringTooLarge` on an
  overdue key removes the overdue entry). On a live key, `WRONGTYPE` or
  `stringTooLarge` leaves both the value and its deadline intact
  (`stepValue_store`, `stepSorted_store`, `stepValue_deadline`,
  `stepSorted_deadline`).
- **In-place mutation vs. creation vs. overwrite:**
  - Surviving keys mutated in place (`LPUSH`, non-emptying `LPOP`, `APPEND` on
    an existing string, `SETRANGE` on an existing string, non-emptying `ZREM`)
    retain their existing deadline (`stepValue_deadline`, `stepSorted_deadline`).
  - Creating a new key (`SET`, `LPUSH`, `APPEND` including empty suffix `""`,
    non-empty `SETRANGE` on an absent or lazily-expired key) creates a
    persistent entry (`deadline = none`).
  - Plain `SET` (`clearsDeadline = true`) always clears the deadline to `none`,
    including when overwriting a volatile string with identical bytes or
    replacing another value type.
  - Emptying a collection (`LPOP` on a singleton list, `ZREM` removing the last
    member) deletes the entry and its deadline.

## Conservative legacy `Lifetime` bridge

`embedLifetime : Lifetime.Database → Database` embeds the legacy two-type
`Lifetime.Database` (`string`, `list`) into `Data.ClockedStore.Database` via
`Data.Legacy.embedValue`, preserving `now` and every retained entry's value and
deadline — including retained overdue entries (`embedLifetime_store`).

The bridge proves exact reply and retained-state agreement for clock advance,
active sampling, core commands, all nine expiry commands, and legacy `Lifetime`
commands (`embedLifetime_advance`, `embedLifetime_sample`, `stepCore_agrees`,
`stepExpiry_agrees`, `stepLifetime_agrees`). This is strictly a **one-way
embedding** from the two legacy value constructors; the other five `Data.Value`
constructors (`hash`, `memberSet`, `sortedSet`, `array`, `stream`) do **not**
reverse-project to `Lifetime.Database`.

## Verification boundary: universal proofs vs. finite probes vs. open claims

Keep three evidence classes strictly separate:

1. **Universal Lean theorems** (`Silmaril/Servers/Redis/Data/ClockedStore/Thms.lean`,
   proofs in `Silmaril/Proofs/Servers/Redis/Data/ClockedStore/{Basic,Delete,Handlers,Legacy}.lean`):
   - Clock & framing: `advance_now`, `advance_mono`, `advance_entries`,
     `deadline_has_value`, `step_now`, `step_frame`, `sample_frame`, plus
     `SortedSets.zrem_frame`.
   - Cutoff & setter rules: `lookup_at_deadline`, `lookup_past_deadline`,
     `sample_at_or_past_deadline`, `expiry_at_or_before_now`,
     `expiry_after_now`, `persist_deadline`.
   - Data handlers, pre-lookup retention, and deadline-free embeddings:
     `deleteKeys_entries`, `deleteKeys_count`, `stepValue_store`,
     `stepSorted_store`, `stepValue_deadline`, `stepSorted_deadline`,
     `stepValue_beforeLookup`, `stepValue_ofStore`, `stepSorted_ofStore`,
     `stepDel_ofStore`.
   - Legacy `Lifetime` bridge: `embedLifetime_store`, `embedLifetime_advance`,
     `embedLifetime_sample`, `stepCore_agrees`, `stepExpiry_agrees`,
     `stepLifetime_agrees`.
2. **Finite Lean kernel checks** (`Silmaril/Servers/Redis/Data/ClockedStore/Checks.lean`):
   - Concrete `#guard` and `rfl` fixtures covering metadata traces across all
     seven `Data.Value` constructors (including an empty stream), exact
     equality disagreement among lookup / active sample / setter, same-bytes
     `SET` clearing a deadline while another overdue key stays retained,
     ordered `DEL` with duplicates and overdue keys, `LPUSH`/`LPOP`,
     `ZSCORE`/`ZMSCORE`/`ZCOUNT`/`ZREM`, `WRONGTYPE` retention, empty-suffix
     `APPEND`, `GETRANGE`/`SETRANGE`, pre-lookup vs. post-lookup error
     retention on overdue keys, and half-up rounding / upper edge.
3. **Finite Redis OSS 8.12.0 runtime probes:**
   - `tests/servers/redis-data/check_clocked_store.sh` runs against the pinned
     `linux/amd64` Redis `8.12.0` image from [reference.json](../reference.json)
     (`DEBUG SET-ACTIVE-EXPIRE 0` + `EVAL` for fixed command snapshots). It
     exercises all seven value types, both `listpack` and `btree`
     (`zset-max-listpack-entries 0`) sorted sets, `SET` same-bytes deadline
     clearing, `WRONGTYPE` retention, `LPOP`/`ZREM` last-element removal,
     `DEL` duplicates, and pre- vs. post-lookup error retention (`GETRANGE`
     int64, `SETRANGE` negative offset, `SETRANGE` `proto-max-bulk-len`) on
     overdue keys observed with `DBSIZE`.
   - `docs/projects/redis-c1/check_lifetime.sh` covers runtime setter option
     and numeric precedence, immediate command-snapshot equality, half-up
     rounding, and the upper `EXPIRETIME` edge.
4. **Unaudited / unproved claims:**
   - **No C implementation refinement** (0% of Redis C handlers are refined to
     Lean).
   - No dedicated `ClockedStoreAxioms.lean` audit file yet (standard Lean
     axioms only are enforced by repo policy).
   - Lookup-vs.-active equality interleaving is established from pinned source
     audit (`src/db.c`, `src/expire.c`) and Lean theorems/checks rather than
     raced empirically in `check_clocked_store.sh`.

```sh
# Targeted Lean checks (universal theorems + finite kernel fixtures)
lake build --wfail +Silmaril.Servers.Redis.Data.ClockedStore.Checks \
  +Silmaril.Servers.Redis.Lifetime.Checks \
  +Silmaril.Servers.Redis.Lifetime.Expiry.Checks \
  +Silmaril.Servers.Redis.Data.SortedSets.Checks

# Finite Redis OSS 8.12.0 runtime probes (requires Docker linux/amd64 + host net)
bash tests/servers/redis-data/check_clocked_store.sh
bash docs/projects/redis-c1/check_lifetime.sh
```

## Exclusions

Stage B1 models single-DB standalone-primary typed handlers with admitted LP64
requests and explicit clock/sample steps. The following remain **outside** this
slice:

- New wire router, clocked RESP framing, byte-level reply serialization, wire
  replay (`WireHistory`), and `MULTI`/`EXEC` (`WireExec`).
- Background expiry scheduler, scan selection, cycle budgets, and liveness.
- Pub/Sub, keyspace notifications, client tracking, and replication
  (`PEXPIREAT` rewriting/propagation).
- Upstream C implementation refinement, memory limits/eviction (`maxmemory`),
  persistence, and deferred freeing.
- Multi-DB (`SELECT`) and per-connection sessions.
- Subkey expiry (hash-field and set-member deadlines).
- `SET` expiry flags (`EX`/`PX`/`EXAT`/`PXAT`/`KEEPTTL`), `GETEX`, `COPY`,
  `RENAME`, and all unadmitted data commands (such as clocked `ZADD`, `ZRANGE`,
  `MGET`, `MSET`, `STRLEN`, and hash/set/array/stream/bitmap/HLL/LCS handlers).

## Next stages (unproved — roadmap only)

Building on `Data.ClockedStore` without redesigning existing clock-free
`WireHistory`/`WireExec` profiles:

1. **Timed replay and wire seam (Stage B2):** Add a clocked wire/argv layer and
   timed replay with explicit atomic per-command snapshots
   (`commandTimeSnapshot`), explicit linearization/sampling witnesses
   interleaving `advance` and reply-free `sample` steps with client commands,
   and clean `EXEC` batches sharing one snapshot — keeping sequential
   consistency (`SC`) and logical-store vs. retained-store observations
   explicitly separated. Expand admitted handlers (`SET` expiry flags, `GETEX`,
   `COPY`/`RENAME`, `Data.Stream.Generated`, and remaining `Data.Store`
   families).
2. **Timed session and transaction seams (Stage B3+):** Lift multi-DB
   `Session` (`SELECT`, `PING`, `ECHO`, `COPY ... DB`) and watched transactions
   (`WATCH`/`UNWATCH`/dirty `EXECABORT` interaction with passive lookup and
   active sampling) from legacy two-type `Lifetime.Database` onto seven-type
   `Data.ClockedStore`.

None of these next-stage seams are implemented or proved in Stage B1.

[server]: https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2
[snapshot]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c
[db-c]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c
[expire-c]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c
[util-c]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c
[defs]: ../../../../Silmaril/Servers/Redis/Data/ClockedStore/Defs.lean
[thms]: ../../../../Silmaril/Servers/Redis/Data/ClockedStore/Thms.lean
[checks]: ../../../../Silmaril/Servers/Redis/Data/ClockedStore/Checks.lean
[lifetime-defs]: ../../../../Silmaril/Servers/Redis/Lifetime/Defs.lean
[expiry-defs]: ../../../../Silmaril/Servers/Redis/Lifetime/Expiry/Defs.lean
[data-defs]: ../../../../Silmaril/Servers/Redis/Data/Defs.lean
[zset-defs]: ../../../../Silmaril/Servers/Redis/Data/SortedSets/Defs.lean
[zset-thms]: ../../../../Silmaril/Servers/Redis/Data/SortedSets/Thms.lean
