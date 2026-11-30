# Redis C1 coverage reconciliation (post-#6305 / #6349 / #6379 / #6404)

[A2 Phase 5](experimental/wire-sorted-sets.md) extends Phase 4 with five
sorted-set byte routes and six argv shapes. The cumulative profile covers
86 unbatched names and 88 clean EXEC names including `MULTI`/`EXEC`.
The sorted-set binding counts describe the existing typed handlers.

[A2 Phase 4](experimental/wire-bitmaps-extended.md) extends the snapshot below
with two byte routes and thirteen scoped argv shapes. The latest cumulative
dense profile covers 81 unbatched names, 83 clean EXEC names including
`MULTI`/`EXEC`, and 95 raw argv names across the reconciled profiles. The
84 cumulative typed names and the sequential binding counts still apply.
The Phase 4 profile and its evidence shard give the exact dense scope.

Reconciles the pinned Redis Open Source **8.12.0 GA** baseline ([reference.json](reference.json), [inventory.json](inventory.json), [coverage.toml](coverage.toml)) against `origin/main` after A1 [#6305](https://github.com/hiloopai/silmaril-lean/pull/6305) (`WireExec.Strings`) and cumulative A2 phases [#6349](https://github.com/hiloopai/silmaril-lean/pull/6349) (`WireHistory.Foundation` / `WireExec.Foundation`), [#6379](https://github.com/hiloopai/silmaril-lean/pull/6379) (`WireHistory.Keyspace` / `WireExec.Keyspace`), and [#6404](https://github.com/hiloopai/silmaril-lean/pull/6404) (`WireHistory.Bitmaps` / `WireExec.Bitmaps`), updating the prior [#6294](https://github.com/hiloopai/silmaril-lean/pull/6294) reconciliation baseline (`2e1b672474`, post-#6042/#6257).

For the layer-by-layer architecture, consistency taxonomy (`SCOrder` vs. real-time `concurrent`, `Transaction`/`Script`, `Lifetime`/`TimedWatch`, `Replication`/`Ack`/`Recovery`), and baseline composition narrative, see [experimental/architecture-and-coverage.md](experimental/architecture-and-coverage.md) (recorded at `a5d72da9e9b3db36652f44ec875b54abded27368`, [#6151](https://github.com/hiloopai/silmaril-lean/pull/6151)). This document supersedes both the #6151 and #6294 coverage snapshots and records every slice landed through #6404. Earlier baseline counts such as `44/41` or `245/286` refer only to commit `6ad0931ba1`, before counted expiry-free hashes ([data-bindings-hash-counted.toml](data-bindings-hash-counted.toml)), packed bitfields ([data-bindings-packed-bitfields.toml](data-bindings-packed-bitfields.toml)), LCS ([data-bindings-lcs.toml](data-bindings-lcs.toml)), and the subsequent data shards landed; treat old blanket tickets for those families as stale and consult the exact form boundaries in their landed shards.

---

## 1. Reproducible pins and verification commands

| Artifact | Pinned identity | Source |
| --- | --- | --- |
| **Silmaril `origin/main` snapshot** | `ecdc29dfb0f4003ee58e71288e929f7de18cd0e7` (includes #6294 `7188205d45`, A1 #6305 `a79cd60c5a`, A2 Phase 1 #6349 `a9fdcba018`, A2 Phase 2 #6379 `06d221a45e`, A2 Phase 3 #6404 `734c763e34`) | `git rev-parse HEAD` |
| **Redis OSS server** | `8.12.0` GA, commit `215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`, full tarball SHA-256 `e9d9fb3a6e62960f064f5281fcb42e99692d2c420701d151fbe4327ff57e30bd` | [reference.json](reference.json) |
| **Redis documentation** | `redis/docs` commit `6a3fc1a8cfd79f58a63859f1823da66946b8b74f` | [reference.json](reference.json) |
| **Runtime container oracle** | `docker.io/library/redis@sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5` (`linux/amd64`; `docker-library-redis` `e41cf8112292226a063b81737c5478952488da76`) | [reference.json](reference.json) |
| **Bundled modules** | `redisbloom` `v8.12.0` (`2ef7405b...`), `redisearch` `v8.12.1` (`2cb41792...`), `redisjson` `v8.12.0` (`9b3b4f9e...`), `redistimeseries` `v8.12.0` (`376ff7fd...`) | [reference.json](reference.json) |

Reproduce the static schema, link, queue, reconciliation, and layout checks from the repository root (no Docker daemon or Lean build required):

```sh
git rev-parse HEAD
python3 -B docs/projects/redis-c1/experimental/reconcile_sequential.py --ref HEAD
python3 -B docs/projects/redis-c1/experimental/check_sequential.py --counts
python3 -B docs/projects/redis-c1/experimental/test_reconcile_sequential.py
bash scripts/check-layout.sh
```

`reconcile_sequential.py --ref HEAD` runs in `validation.mode = "static_link_check"` (`lean_executed = false`, `differential_executed = false`, `upstream_probes_executed = false`). Full registry regeneration (`generate_inventory.py --check`) and live differential/probe scripts additionally require the pinned `redis/redis` `8.12.0` checkout and Docker (`linux/amd64`, `--network host`). For the A1/A2 Lean kernel checks, axiom audits, and pinned Redis `8.12.0` differentials, see the exact commands in [wire-string-exec.md](experimental/wire-string-exec.md), [wire-foundation.md](experimental/wire-foundation.md), [wire-keyspace.md](experimental/wire-keyspace.md), and [wire-bitmaps.md](experimental/wire-bitmaps.md).

---

## 2. Explicit denominators, accounting, and non-enumerable forms

Do not conflate **registry rows**, **top-level roots**, **subcommands**, **command names**, **modeled form records**, and **distinct argv forms/shapes**. One registry entry can have multiple modeled forms or argv shapes (for example, `FoundationArgv` adds **9** forms / **8** distinct mixed names because plain `SET` overlaps `StringArgv`, and **6** first-byte-route names; `BitmapArgv` adds **3** names / **6** argv shapes). Two entries (`lpop`, `set`) appear in two reconciled sequential shards, and `COMMAND INFO` does not enumerate optional flag combinations or handler-parsed subforms. In particular, `reconcile_sequential.py` counts **recipe/shard declarations and registry-entry links**, not exhaustive legal syntax.

### 2.1 Shard discovery and ledger schema variants

- **Alternate shard naming:** `reconcile_sequential.py` discovers every `docs/projects/redis-c1/*.toml` file whose name contains `"-bindings"`. That matches **13** `data-bindings*.toml` files plus **`sorted-set-bindings.toml`** (14 shards total).
- **Schema and ledger variants:**
  - `data-bindings-bitmaps.toml` omits the per-form `coverage` field on all 5 records (dense-only with `bitmap-default-roaring no`), whereas the other 13 shards assign `full`, `partial`, or `relational`.
  - Gap sections across shards use four accepted keys (`deferred`, `remaining`, `gaps` mapped to `open`; `excluded` mapped to `excluded`), and queue links vary across `batch` (integer), `queue` (fragment path), `queue_batch` (string), or omitted.
  - Non-reconciled shards outside `reconcile_sequential.py` vary between `upstream_refinement = "unproved"` and `implementation_refinement = "unproved"`, and between `[[form]]`, `[form.<cmd>]`, and `[forms.<cmd>]`; [experimental/hash-field-deadlines.md](experimental/hash-field-deadlines.md) (#6142) has no companion `.toml` shard.

### 2.2 Registry denominators ([inventory.json](inventory.json))

| Scope | Total entries | Top-level (containers) | Registered subcommands | Leaf entries (fixed arity / variadic-or-optional) |
| --- | ---: | ---: | ---: | ---: |
| **Full `inventory.json` rows** | **718** | 465 (24) | 253 | 694 (includes 3 source-only) |
| **Discoverable union** (all 5 profiles) | **715** | 462 (24) | 253 | **691** (264 `arity > 0` / 427 `arity < 0`) |
| **`standalone-core` reconciled** | **471** | 319 (19) | 152 | 452 (includes 3 source-only: `bitconvert`, `bitroarop`, `sflush`) |
| **`standalone-core` visible** (455 core + 13 in-tree vector sets) | **468** | 316 (19) | 152 | **449** (206 `arity > 0` / 243 `arity < 0`) |
| **Bundled modules** (standalone; Bloom 52, Search 125, JSON 25, TS 23) | **225** | 145 (5) | 80 | 220 |
| **Sentinel-exclusive** (absent from server modes) | **22** | — | — | — |

### 2.3 Non-enumerable forms and honest lower bounds

- **Honest lower bound on distinct command forms:** **449** across visible `standalone-core` (**691** across the 715-entry discoverable union), counting one canonical form per non-container leaf entry.
- **Why total forms are not enumerable from the registry:** **243** of the 449 `standalone-core` leaf entries (**427** of 691 in the union) have `arity < 0`, covering variadic arguments, optional modifiers, repeated flags, and handler-parsed subcommands (such as `CLUSTER MIGRATION STATUS`). Even fixed-arity entries (`arity > 0`) can split into multiple semantic forms (e.g., `LMOVE` has 4 direction pairs). In [experimental/sequential-queue.toml](experimental/sequential-queue.toml), **23** open form boundaries explicitly mark commands whose option/state splits remain unresolved.
- **Never infer whole-root completion from one modeled form:**
  - `set` has **11** modeled form records across `data-bindings.toml` + `data-bindings-strings.toml` and **10** framed argv forms across `FoundationArgv` (plain `SET key value`) + `StringArgv` (**9** conditional/`GET` forms), yet still excludes `EX`/`PX`/`EXAT`/`PXAT`/`KEEPTTL`/`IFDEQ`/`IFDNE` and repeated modifiers.
  - `copy` admits `COPY source destination [REPLACE]` only and excludes explicit `DB` (including `DB 0`), repeated `REPLACE`, and NUL-suffixed option tokens.
  - `xadd` models explicit-ID insertion only and excludes `*`, `ms-*`, `NOMKSTREAM`, `MAXLEN`/`MINID`, and `IDMP`/`IDMPAUTO`.
  - `getex` models option-free `GETEX key` only and excludes `EX`/`PX`/`EXAT`/`PXAT`/`PERSIST`.
  - `pfadd` covers 1 of 3 `hll` entries (`pfcount`, `pfmerge` unmodeled; `pfdebug`/`pfselftest` unmodeled).
  - `client|unblock` is the only modeled `CLIENT` subcommand (1 of 20+ registered `client|*` entries), and only for `ERROR` in `BlockingLists`.
  - `bitfield`/`bitfield_ro` and dense bitmaps (`getbit`, `setbit`, `bitcount`, `bitpos`, `bitop`) exclude native Roaring bitmaps (`bitmap-default-roaring yes`); framed `BitmapArgv` (#6404) covers 3 of those 5 dense bitmap entries (`getbit`, `setbit`, `bitcount`) and excludes `bitpos`/`bitop`.

---

## 3. Coverage separated by verification layer

Each layer carries a different claim. Never sum overlapping shards across layers. All post-main counts below are independently verified from the landed Lean modules on `origin/main` (`ecdc29dfb0`) against the prior [#6294](https://github.com/hiloopai/silmaril-lean/pull/6294) baseline.

| Layer | Prior #6294 baseline | Current `main` (`ecdc29dfb0`, denom = **468**) | Exact scope & deduplicated union accounting |
| --- | ---: | ---: | --- |
| **1. Formal model (all Lean slices)** | **148** | **148** | Unchanged (`0` new typed commands in #6305/#6349/#6379/#6404). Deduplicated union of **111** entries in 14 reconciled `Data.Store` shards + **37** entries appearing only in non-sequential/legacy/deadline/cluster/pubsub/script/session/tx/replication slices (147 top-level + 1 subcommand `client\|unblock`). Counts entries with **at least one modeled slice, not full entry semantics**. **320** visible `standalone-core` entries (+ 225 bundled-module, 22 Sentinel-only, 3 source-only) have **no** Lean model. |
| **1a. Sequential `Data.Store` shards** (`reconcile_sequential.py`) | **111** (138 forms) | **111** (138 forms) | Unchanged (111 of 286 queued; 175 queued + 182 unqueued = 357 unlinked). **138** modeled form records across **14** shards: **74** `full`, **53** `partial`, **6** `relational`, **5** dense-bitmap forms omitting explicit `coverage` (`bitmap-default-roaring no`). Entry breakdown: **67** `full`-only, **33** `partial`-only, **4** `relational`-only, **2** mixed `full`+`partial` (`spop`, `srandmember`), **5** omitted-`coverage`. **44** form records declare local exclusions; **94** entries have explicit gap records. |
| **2. Raw argv grammar** (`List Bytes` parsers) | **77** | **93** (+16) | **81** entries wired to `Wire.readFrame` + **12** unwired (`Session.parse`: `select`, `ping`, `echo`; `Lifetime.Expiry.parse`: 9 key-expiry commands). Adds **+16** first-byte-route names over #6294: **+6** `FoundationArgv` (`append`, `strlen`, `getrange`, `setrange`, `mget`, `mset`; `get`, `del`, plain `set` already had byte routes), **+7** `KeyspaceArgv` (`exists`, `type`, `rename`, `renamenx`, `copy`, `unlink`, `touch`), **+3** `BitmapArgv` (`getbit`, `setbit`, `bitcount`). Partial per entry where options are excluded. |
| **3. Wire framing & drivers** (`Resp` + `Wire`) | **65** | **81** (+16) | Multibulk (`Resp`) + 65,536-octet inline (`Wire`) request framing wired to the **79** cumulative mixed unbatched data names + **2** `WireExec` controls (`multi`, `exec`). All 5 legacy `Syntax.parse` names are now also inside the cumulative mixed router (`lpush`/`lpop` via `ListArgv`; `get`/`del`/plain `set` via `FoundationArgv`; optioned `set` via `StringArgv`). **0** RESP3 wire framing/response encoders; **0** `Servers.Tcp` transport integration. |
| **4. Typed history & clean EXEC** | **62** default decoded / **72** mixed typed / **61** unbatched / **52** orig EXEC (**63** post-#6305) | **62** default decoded / **84** cumulative typed / **79** mixed unbatched / **81** mixed clean EXEC (**52** orig EXEC) | Default `Data.AdmissibleHistory.atomic` & `Data.TypedExec`: **62** decoded entries (5 shards). Cumulative `WireHistory.Bitmaps.Request` / `WireExec.Bitmaps`: **84** typed entries across 8 shards (**79** argv-routed + **5** typed-only: `hgetex`, `hincrby`, `hrandfield`, `bitpos`, `bitop`); **27** entries in the other 6 sequential `Data.Store` shards (`SortedSets` 9, `Arrays` 9, `Stream` 5, `PackedBitfields` 2, `Lcs` 1, `HyperLogLog` 1) are not yet in `WireHistory.Bitmaps.Request`. Framed cumulative profile: **79** mixed unbatched / **81** mixed clean EXEC incl. `MULTI`/`EXEC` (all prior profiles preserved backward-compatibly; see §4.3). |
| **5. Runnable VM** | **5** legacy / **2** typed | **5** legacy / **2** typed | Unchanged (A3 VM remains distinct). `Trace.run` ([tools/redis-trace/Demo.lean](../../../tools/redis-trace/Demo.lean)): 5 legacy core commands, deterministic real-time linearizability. `Trace.Typed.run` ([tools/redis-trace/TypedDemo.lean](../../../tools/redis-trace/TypedDemo.lean), #6244): **2** decoded commands (`hgetall`, counted `spop`), relational choice-trace SC replay. |
| **6. Empirical comparison** (Redis `8.12.0` container) | **138 / 138** seq + slices | **138 / 138** seq + slices (+4 A1/A2 wire differentials) | **111** per-form differential samples + **27** shard-fixture-only (`0` undeclared) across 14 `tests/servers/redis-data/check*.py` runners; **16** targeted RESP3 probe cases ([sequential-probes.json](experimental/sequential-probes.json)); plus finite Redis `8.12.0` differentials for #6305, #6349, #6379, #6404 (`check_wire_string_exec.py`, `check_wire_foundation.py`, `check_wire_keyspace.py`, `check_wire_bitmaps.py`) and earlier slices. Finite empirical comparison only — not full Redis. |
| **7. Upstream C refinement** | **0 / 148** | **0 / 148** (**0 / 138** forms) | **Unproved everywhere.** Every shard declares `upstream_refinement = "unproved"` (or `implementation_refinement = "unproved"`). |

---

## 4. Reconciling #6294 with A1 (#6305) and cumulative A2 (#6349, #6379, #6404)

Four Redis PRs merged on top of #6294 (`7188205d45`), implementing Deliverable A1 and Phases 1–3 of Deliverable A2 with **zero new typed store commands** and **zero changes to `Trace.Typed` (A3)**:

| PR (merge SHA) | Phase & Lean namespaces | Exact admitted command forms & count deltas | Exact omissions & boundary diagnostics | Evidence links (doc, shard, theorems, axioms, differential) |
| --- | --- | --- | --- | --- |
| **[#6305](https://github.com/hiloopai/silmaril-lean/pull/6305)** (`a79cd60c5a`) | **A1** — Generic clean EXEC bridge + `WireExec.Strings` | Parameterizes `Data.TypedExec` / `WireExec` (`atomicWith`, `wireReplayWith`, `wireOutcomesWith_iff`, `replay_execWith`) and admits the **19** already-parsed `StringArgv` forms (**11** entries) into clean framed `MULTI`/`EXEC`. Mixed unbatched stays **61**; mixed clean EXEC rises **52 → 63** (incl. `MULTI`/`EXEC`). **0** new first-byte routes. | Excludes dirty/rejected queues, `WATCH`, `DISCARD`, expiry/timing, blocking, ACL, Cluster, response encoding, transport, VM execution; retains `StringArgv` exclusions (plain `SET`, `SET` TTL/digest/repeated flags, `GETEX` options). | [wire-string-exec.md](experimental/wire-string-exec.md), [wire-string-exec.toml](experimental/wire-string-exec.toml), [Defs](../../../Silmaril/Servers/Redis/WireExec/Strings/Defs.lean), [Thms](../../../Silmaril/Servers/Redis/WireExec/Strings/Thms.lean), [Checks](../../../Silmaril/Servers/Redis/WireExec/Strings/Checks.lean), [WireStringExecAxioms.lean](../../../tests/servers/redis-data/WireStringExecAxioms.lean), [check_wire_string_exec.py](../../../tests/servers/redis-data/check_wire_string_exec.py) |
| **[#6349](https://github.com/hiloopai/silmaril-lean/pull/6349)** (`a9fdcba018`) | **A2 Phase 1** — `FoundationArgv`, `WireHistory.Foundation`, `WireExec.Foundation` | Adds **9** foundation forms: `GET key`, plain `SET key value`, `DEL key [key ...]`, `APPEND key value`, `STRLEN key`, `GETRANGE key start end`, `SETRANGE key offset value`, `MGET key [key ...]`, `MSET key value [key value ...]`. Adds **8** distinct mixed names (plain `SET` overlaps `StringArgv`) and **6** first-byte-route names (`append`, `strlen`, `getrange`, `setrange`, `mget`, `mset`; `get`, `del`, `set` already had legacy `Syntax` routes). Mixed unbatched **61 → 69**; clean EXEC **63 → 71**. Typed union unchanged at **72** (`Data.Command` already inhabited `WireHistory.Strings.Request`). | `LPUSH`/`LPOP` stay on `ListArgv`; optioned `SET` stays on `StringArgv`. Excludes noncanonical range integers and malformed argv in clean logs, `SET` TTL/`KEEPTTL`/digest/repeated `GET`, `WATCH`/`DISCARD`/dirty queues, expiry, response encoding, transport, VM. | [wire-foundation.md](experimental/wire-foundation.md), [wire-foundation.toml](experimental/wire-foundation.toml), [FoundationArgv](../../../Silmaril/Servers/Redis/FoundationArgv/Defs.lean), [History Thms](../../../Silmaril/Servers/Redis/WireHistory/Foundation/Thms.lean), [EXEC Thms](../../../Silmaril/Servers/Redis/WireExec/Foundation/Thms.lean), [Checks](../../../Silmaril/Servers/Redis/WireExec/Foundation/Checks.lean), [WireFoundationAxioms.lean](../../../tests/servers/redis-data/WireFoundationAxioms.lean), [check_wire_foundation.py](../../../tests/servers/redis-data/check_wire_foundation.py) |
| **[#6379](https://github.com/hiloopai/silmaril-lean/pull/6379)** (`06d221a45e`) | **A2 Phase 2** — `KeyspaceArgv`, `WireHistory.Keyspace`, `WireExec.Keyspace` | Adds **7** keyspace forms (all **7** first-byte routes): `EXISTS key [key ...]`, `TYPE key`, `RENAME source destination`, `RENAMENX source destination`, `COPY source destination [REPLACE]`, `UNLINK key [key ...]`, `TOUCH key [key ...]`. Mixed unbatched **69 → 76**; clean EXEC **71 → 78**; typed union **72 → 79**. | Diagnostics `wrongArity` / `copyOptions`. Excludes explicit `DB` (including `DB 0`), repeated `REPLACE`, NUL-suffixed `REPLACE` bulk tokens, key enumeration (`DBSIZE`/`KEYS`/`RANDOMKEY`), `TOUCH` metadata / lazy-free timing, expiry, `WATCH`/`DISCARD`/dirty queues, RESP3/response encoding/transport/VM. | [wire-keyspace.md](experimental/wire-keyspace.md), [wire-keyspace.toml](experimental/wire-keyspace.toml), [KeyspaceArgv](../../../Silmaril/Servers/Redis/KeyspaceArgv/Thms.lean), [History Thms](../../../Silmaril/Servers/Redis/WireHistory/Keyspace/Thms.lean), [EXEC Thms](../../../Silmaril/Servers/Redis/WireExec/Keyspace/Thms.lean), [Checks](../../../Silmaril/Servers/Redis/WireExec/Keyspace/Checks.lean), [WireKeyspaceAxioms.lean](../../../tests/servers/redis-data/WireKeyspaceAxioms.lean), [check_wire_keyspace.py](../../../tests/servers/redis-data/check_wire_keyspace.py) |
| **[#6404](https://github.com/hiloopai/silmaril-lean/pull/6404)** (`734c763e34`) | **A2 Phase 3** — `BitmapArgv`, `WireHistory.Bitmaps`, `WireExec.Bitmaps` | Adds **3** dense-bitmap names (**6** argv shapes, all **3** first-byte routes): `GETBIT key offset`, `SETBIT key offset value`, and `BITCOUNT` (`key`, `key start end`, `key start end BYTE`, `key start end BIT`), under `bitmap-default-roaring no`. Mixed unbatched **76 → 79**; clean EXEC **78 → 81**; typed union **79 → 84** (because `Data.Bitmaps.Command` also contains typed-only `bitpos`, `bitop`). | Diagnostics `wrongArity`, `countSyntax`, `offsetInteger`, `bitInteger`, `rangeInteger`. Excludes `BITPOS`, `BITOP`, `BITFIELD`/`BITFIELD_RO`, `BITRANGEINTARRAY`, `BITCONVERT`/`BITROAROP`, native Roaring bitmaps, noncanonical/overflowing LP64 numerals, NUL-suffixed unit tokens (`bIt\x00\xff`), `BITCOUNT` single-endpoint queuing in `MULTI`, expiry, `WATCH`/`DISCARD`/dirty queues, RESP3/response encoding/transport/VM. | [wire-bitmaps.md](experimental/wire-bitmaps.md), [wire-bitmaps.toml](experimental/wire-bitmaps.toml), [BitmapArgv](../../../Silmaril/Servers/Redis/BitmapArgv/Thms.lean), [History Thms](../../../Silmaril/Servers/Redis/WireHistory/Bitmaps/Thms.lean), [EXEC Thms](../../../Silmaril/Servers/Redis/WireExec/Bitmaps/Thms.lean), [Checks](../../../Silmaril/Servers/Redis/WireExec/Bitmaps/Checks.lean), [WireBitmapsAxioms.lean](../../../tests/servers/redis-data/WireBitmapsAxioms.lean), [check_wire_bitmaps.py](../../../tests/servers/redis-data/check_wire_bitmaps.py) |

### 4.1 Shared parser, handler, and replay seams

Every cumulative A2 phase plugs into the same parameterized architecture without duplicating framing, scheduling, or transaction proofs:

- **Framing & lexical/argv reuse:** All phases share `Wire.readFrame` (multibulk + 65,536-octet inline). `FoundationArgv` delegates `GET`, `DEL`, and 2-operand `SET` to `Syntax.parse` + `Data.Legacy.embedCommand`, reuses `ListArgv.decimal?` for `GETRANGE`/`SETRANGE` (passing out-of-range canonical integers through to `Data.step` to preserve handler error precedence), and reuses `StringArgv.Internal.readPairs` for `MSET`. `BitmapArgv` reuses `ListArgv.signed?` (canonical signed LP64) and `ListArgv.Keyword` (`BYTE`/`BIT`).
- **Router & handler composition:** `WireHistory.routeWith` ([WireHistory/Defs.lean](../../../Silmaril/Servers/Redis/WireHistory/Defs.lean)) composes an inherited router with a disjoint `Option (Except AddedErr Added)` selector: `none` falls through while a selected route owns both its successes and its rejections (`inherited_unselected`, `decode_selected`, `decode_inherited`). `WireHistory.decodeFrameWith` preserves the exact following byte suffix even on argv rejection. `Data.Sequential.sumAtomic` ([Data/Sequential/Defs.lean](../../../Silmaril/Servers/Redis/Data/Sequential/Defs.lean)) combines the inherited relational `observedStep` (preserving concrete `HGETALL` orders and `SPOP` samples) with each new family's `State.Atomic Data.Store Req Data.Response`.
- **Unbatched & clean EXEC replay bridge:** `WireHistory.decodeLogWith`, `WireHistory.completeWith`, and `WireHistory.wireReplayWith` feed unbatched histories. `Data.TypedExec.atomicWith`, `WireExec.decodeClientWith`, `WireExec.completeWith`, `WireExec.wireReplayWith`, `WireExec.wireOutcomesWith_iff`, and `WireExec.replay_execWith` ([WireExec/Thms.lean](../../../Silmaril/Servers/Redis/WireExec/Thms.lean)) lift any shared-store router into clean `MULTI`/`EXEC` replay. `WireExec.Bitmaps.observer_before_or_after` ([WireExec/Bitmaps/Thms.lean](../../../Silmaril/Servers/Redis/WireExec/Bitmaps/Thms.lean)) adds the two-client read-only isolation theorem over one `EXEC` and one read-only observer.

### 4.2 Backward-compatible profiles vs. cumulative profile

PR #6305 closed the #6226/#6257 split while preserving every earlier profile unchanged as a backward-compatible entry point. Do not conflate the original narrower `WireExec` (**52**) with the cumulative profile (**81**):

| Profile | PR | Role | Typed `Request` union | Framed unbatched names | Framed clean EXEC names (incl. `MULTI`/`EXEC`) |
| --- | --- | --- | ---: | ---: | ---: |
| `Data.AdmissibleHistory` / `Data.TypedExec` | #6154 | Backward-compatible decoded baseline (5 shards) | **62** | — | — |
| `WireHistory` / `WireExec` | #6205 / #6226 | Backward-compatible original framed profile (`List`+`Hash`+`Set`) | **62** | **50** | **52** |
| `WireHistory.Strings` / `WireExec.Strings` | #6257 / #6305 | Backward-compatible A1 profile (+19 `StringArgv` forms) | **72** | **61** | **63** |
| `WireHistory.Foundation` / `WireExec.Foundation` | #6349 | Backward-compatible A2 Phase 1 (+9 foundation forms / +8 mixed names / +6 first byte routes) | **72** | **69** | **71** |
| `WireHistory.Keyspace` / `WireExec.Keyspace` | #6379 | Backward-compatible A2 Phase 2 (+7 keyspace forms / +7 first byte routes) | **79** | **76** | **78** |
| **`WireHistory.Bitmaps` / `WireExec.Bitmaps`** | **#6404** | **Current cumulative mixed framed profile** (+3 bitmap names / +6 argv shapes / +3 first byte routes) | **84** | **79** | **81** |

### 4.3 Scoped proof claim and empirical boundary

- **What is proved in Lean (scoped model):** For finite completed client byte logs under sequential consistency with per-client program order and at most one clean `MULTI`/FIFO/`EXEC` batch per client:
  1. `wireReplay_iff` and `wireOutcomes_iff` prove exact correspondence between framed byte-log replay and typed `Data.Store` execution, preserving **exact concrete replies** (including `WRONGTYPE` and handler errors at their original positions, concrete `HGETALL` orders, and `SPOP` samples), **original frame/occurrence IDs**, and the **entire final `Data.Store`**.
  2. `replay_exec` (`WireExec.replay_execWith`) recovers `MULTI` (`OK`), `QUEUED`, and `EXEC` replies together with the contiguous typed FIFO execution, exact queued frame IDs, ordered reply vector, and connecting prefix/suffix stores.
  3. `WireExec.Bitmaps.observer_before_or_after` proves that when a second client executes a single read-only observation concurrently with one `EXEC`, the observer reads either the **entire initial store** (before `EXEC`) or the **entire final store** (after `EXEC`), with the typed FIFO connecting those exact two stores in both schedules.
- **What is empirically checked (finite Redis `8.12.0` comparison):** Each A1/A2 phase exports exact Lean-generated multibulk and inline request bytes and runs them against the pinned `linux/amd64` Redis `8.12.0` container (including separate-connection before/after observer runs, full finite fixture store and `DBSIZE` checks, and excluded-boundary pipelines). This is **finite differential evidence only** — **not** a C-implementation refinement proof and **not** full Redis (no `WATCH`/`DISCARD`/dirty queues, expiry/timing, Roaring bitmaps, ACL/resource failures, RESP3, response encoding, network transport, or VM execution).

---

## 5. Earlier baseline slices landed between `a5d72da9e` (#6151) and #6294 (`2e1b672474`)

`Data.Value` in [Silmaril/Servers/Redis/Data/Defs.lean](../../../Silmaril/Servers/Redis/Data/Defs.lean) holds **7** logical types (`string`, `list`, `hash`, `memberSet`, `sortedSet`, `array`, `stream`). The 14 sequential `Data.Store` shards reconciled by `reconcile_sequential.py` remain unchanged at **111** distinct entries / **138** form records:

### 5.1 Sequential `Data.Store` shards added after #6151 (7 → 14 shards, 65 → 111 entries, 83 → 138 forms)

| PR | Slice / Lean namespace | Shard | Forms (`full`/`part`/`rel`/`none`) | Distinct entries | Empirical runner |
| --- | --- | --- | --- | ---: | --- |
| **#6038** | Dense bitmaps (`Data.Bitmaps`) | [data-bindings-bitmaps.toml](data-bindings-bitmaps.toml) | 5 (0 / 0 / 0 / 5) | 5 | `tests/servers/redis-data/check_bitmaps.py` |
| **#6025** | Extended strings (`Data.Strings`) | [data-bindings-strings.toml](data-bindings-strings.toml) | 19 (9 / 10 / 0 / 0) | 11 | `tests/servers/redis-data/check_strings.py` |
| **#6044** | HyperLogLog `PFADD` (`Data.HyperLogLog`) | [data-bindings-hyperloglog.toml](data-bindings-hyperloglog.toml) | 1 (0 / 1 / 0 / 0) | 1 | `tests/servers/redis-data/check_hyperloglog.py` |
| **#6010** | Sorted sets (`Data.SortedSets`) | [sorted-set-bindings.toml](sorted-set-bindings.toml) | 9 (8 / 1 / 0 / 0) | 9 | `tests/servers/redis-data/check_sorted_sets.py` |
| **#6045** | Sparse arrays (`Data.Arrays`) | [data-bindings-arrays.toml](data-bindings-arrays.toml) | 9 (2 / 7 / 0 / 0) | 9 | `tests/servers/redis-data/check_arrays.py` |
| **#6029** | Streams core (`Data.Stream`) | [data-bindings-streams.toml](data-bindings-streams.toml) | 5 (2 / 3 / 0 / 0) | 5 | `tests/servers/redis-data/check_stream.py` |
| **#6042** | Keyspace ops (`Data.Keyspace`, exhaustive `TYPE` across all 7 `Data.Value` types) | [data-bindings-keyspace.toml](data-bindings-keyspace.toml) | 7 (6 / 1 / 0 / 0) | 7 | `tests/servers/redis-data/check_keyspace.py` |

*(Baseline 7 shards unchanged: `data-bindings.toml` 11 forms / 11 entries, `data-bindings-lists.toml` 17 / 17, `data-bindings-hash.toml` 16 / 14, `data-bindings-hash-counted.toml` 8 / 3, `data-bindings-sets.toml` 23 / 18, `data-bindings-lcs.toml` 6 / 1, `data-bindings-packed-bitfields.toml` 2 / 2. Per-shard distinct entries sum to 113 because `lpop` appears in both `data-bindings` and `data-bindings-lists` and `set` appears in both `data-bindings` and `data-bindings-strings`; deduplicated total = **111**.)*

### 5.2 Non-sequential, argv, history, VM, deadline, Pub/Sub, and Cluster slices landed between #6151 and #6294

- **Deadlines, Pub/Sub, Cluster:** `Data.Hash.Deadlines` (#6142, [hash-field-deadlines.md](experimental/hash-field-deadlines.md)), `Cluster.Migration` (#6148, [slot-migration.md](experimental/slot-migration.md)), `PubSub.Pattern` (#6163, [pattern-pubsub.md](pattern-pubsub.md)), `Data.Hash.CountedDeadlines` (#6166, [counted-hash-deadlines.md](experimental/counted-hash-deadlines.md)).
- **Pre-A1 argv, histories, EXEC, VM:** `Data.TypedExec` (#6154, [typed-exec.md](experimental/typed-exec.md)), `HashArgv` (#6186, [hash-argv.md](experimental/hash-argv.md)), `SetArgv` (#6193, [set-argv.md](experimental/set-argv.md)), `WireHistory` (#6205, [wire-admissible-histories.md](experimental/wire-admissible-histories.md)), `StringArgv` (#6215, [string-argv.md](experimental/string-argv.md)), `WireExec` (#6226, [wire-exec.md](experimental/wire-exec.md)), `Trace.Typed` (#6244, [typed-choice-trace.md](experimental/typed-choice-trace.md)), `WireHistory.Strings` (#6257, [wire-string-histories.md](experimental/wire-string-histories.md)).

---

## 6. Per-batch sequential queue status (286 queued visible `standalone-core` entries)

Reproduced from `reconcile_sequential.py --ref HEAD` and `check_sequential.py --counts` at `ecdc29dfb0`:

| Batch | Modeled / Total | Remaining | Batch | Modeled / Total | Remaining |
| --- | ---: | ---: | --- | ---: | ---: |
| `lists-local` | **18 / 18** | 0 (10 partial) | `stream-data` | **5 / 14** | 9 |
| `sets-local` | **18 / 19** | 1 (`sscan`) | `hll` | **1 / 3** | 2 |
| `hash-local` | **17 / 18** | 1 (`hincrbyfloat`) | `lists-blocking` | 0 / 6* | 6 |
| `bitmap` | **7 / 8** | 1 (`bitrangeintarray`; 5 dense-only) | `zset-blocking` | 0 / 4 | 4 |
| `shared-strings` | **19 / 26** | 7 | `key-expiry` | 0 / 9* | 9 |
| `keyspace-local` | **8 / 13** | 5 | `hash-expiry` | 0 / 9* | 9 |
| `arrays-local` | **9 / 18** | 9 | `set-expiry` | 0 / 9 | 9 |
| `zset-local` | **9 / 33** | 24 | `hash-import` | 0 / 5 | 5 |
| `geo` | 0 / 10 | 10 | `stream-groups` | 0 / 16 | 16 |
| `connection` | 0 / 26* | 26 | `metadata` | 0 / 8 | 8 |
| `scan` | 0 / 4 | 4 | `sort` | 0 / 2 | 2 |
| `serialization` | 0 / 3 | 3 | `cross-db` | 0 / 2 | 2 |
| `hll-debug` | 0 / 2 | 2 | `server-clock` | 0 / 1 | 1 |
| `bitmap-propagation` | 0 / 0 (2 source-only) | — | **Unqueued visible** | **0 / 182*** | 182 |

*(\* Asterisks mark batches/unqueued groups with entries modeled outside the 14 sequential `Data.Store` shards: `lists-blocking` has `blpop`/`brpop` in `BlockingLists`; `key-expiry` has all 9 in legacy `Lifetime.Expiry`; `hash-expiry` has all 9 in `Data.Hash.Deadlines`; `connection` has `select`/`ping`/`echo`/`client|unblock` in `Session`/`BlockingLists`; unqueued has `multi`/`exec`/`discard`/`watch`/`unwatch`/`subscribe`/`unsubscribe`/`psubscribe`/`punsubscribe`/`publish`/`eval`/`asking`/`wait` in separate legacy/experimental slices.)*

---

## 7. C1 residual gaps and recommended next bounded phase

**Completed since #6294:** Deliverable **A1** (#6305) and Deliverable **A2 Phases 1–3** (#6349 Foundation, #6379 Keyspace, #6404 Dense Bitmaps `GETBIT`/`SETBIT`/`BITCOUNT`) are landed on `main`. Deliverable **A3** (`Trace.Typed` VM expansion) remains an explicitly distinct track and is untouched.

### Recommended next bounded phase (one-PR seam)

**Deliverable A2 Phase 4 — Dense Bitmap Completion (`BITPOS` + `BITOP`)**
- **Scope (single bounded PR):** Add argv decoding and mixed framed unbatched + clean `EXEC` routing for the remaining **2** dense-bitmap entries (`BITPOS key bit [start [end [BYTE|BIT]]]` and `BITOP <AND|OR|XOR|NOT|DIFF|DIFF1|ANDOR|ONE> destkey key [key ...]`), completing all **5 / 5** `Data.Bitmaps` entries under `bitmap-default-roaring no` (lifting mixed unbatched **79 → 81**, mixed clean `EXEC` **81 → 83**, framed **81 → 83**, raw argv **93 → 95**).
- **Rooted in actual shared dependencies:**
  1. `Data.Bitmaps.Command` ([Data/Bitmaps/Defs.lean](../../../Silmaril/Servers/Redis/Data/Bitmaps/Defs.lean)) **already defines** `.bitpos` and `.bitop`, and `WireHistory.Bitmaps.Request` / `Data.Bitmaps.atomic` **already include and handle them** with `Data.Response` — **0** new `Data.Store` types, **0** new `Data.Response` constructors, and **0** new request-sum layers.
  2. Reuses `BitmapArgv`'s existing `ListArgv.signed?`, `ListArgv.Keyword`, and `RangeUnit`, plus `WireHistory.routeWith`, `WireHistory.wireReplayWith`, `WireExec.wireReplayWith`, `WireExec.replay_execWith`, and `WireExec.Bitmaps.observer_before_or_after` — **0** float, stream-ID, glob, or clock parsers.
  3. Cleanly closes the exact dense-bitmap argv gap left open by #6404 (including `BITOP NOT` single-source arity and `BITPOS` unit-requires-end syntax boundaries) without bundling unrelated response-type refactors or VM work.

### Candidate follow-up comparison by actual shared dependencies

| Candidate scope | Exact remaining surface | Actual shared dependencies in codebase | Leverage / notes |
| --- | --- | --- | --- |
| **A2 Phase 4 (Recommended next PR) — Dense Bitmap Completion (`BITPOS` + `BITOP`)** | 2 entries (`bitpos`, `bitop`) already in `Data.Bitmaps.Command` | **None beyond #6404** (`Data.Bitmaps.atomic`, `ListArgv.signed?`, `ListArgv.Keyword`, `RangeUnit`, `WireHistory.routeWith`, `WireExec.replay_execWith`; 0 new `Request`/`Response` types) | Tightest one-PR seam; completes 5/5 dense bitmaps in mixed framed unbatched & clean EXEC. |
| **A2 Follow-up — Remaining 3 `Hash` argv routes (`HGETEX`, `HINCRBY`, `HRANDFIELD`)** | 3 typed-only entries already in `Data.AdmissibleHistory.Request` (`hgetex` option-free counted, `hincrby`, `hrandfield`) | Already in `Data.AdmissibleHistory.Request` & `Data.Response`; `HGETEX`/`HINCRBY` reuse `HashArgv` counted-field reader + `ListArgv.signed?`; `HRANDFIELD` requires extending `HashArgv` relational sample-choice observation | Closes the last 3 typed-only entries in `Data.AdmissibleHistory.Request` (leaving 0 typed-only entries once `BITPOS`/`BITOP` also land). |
| **A2 Follow-up — `Stream` core argv (5 entries)** | `XADD` (explicit IDs), `XDEL`, `XLEN`, `XRANGE`, `XREVRANGE` | `Data.Stream.atomic` already uses `Data.Response` + `Data.Sequential.sumAtomic`; needs new stream-ID / range-bound byte parser (`ms-seq`, `-`, `+`, `(id`, `COUNT`) | Self-contained 5-entry family with no `Response` refactor. |
| **A2 Follow-up — `SortedSets` core argv (9 entries)** | `ZADD`, `ZCARD`, `ZCOUNT`, `ZMSCORE`, `ZRANGE`, `ZRANK`, `ZREM`, `ZREVRANK`, `ZSCORE` | `Data.SortedSets.atomic` already uses `Data.Response` + `Data.Sequential.sumAtomic`; needs binary64 float / score-bound byte parsers (`ZADD`, `ZCOUNT`, `ZRANGE BYSCORE`, `inf`/`-inf`/`(` bounds) | Highest float-parsing complexity among `Data.Response` families; keep as its own PR. |
| **A2 Follow-up — Local-`Response` families (`Arrays` 9, `PackedBitfields` 2, `Lcs` 1) & `HyperLogLog` (`PFADD`, 1)** | Remaining 13 entries across 4 sequential shards (`Data.Arrays`, `Data.PackedBitfields`, `Data.Lcs`, `Data.HyperLogLog`) | `Data.Arrays`, `Data.PackedBitfields`, and `Data.Lcs` each define a **local `Response`/`Error` type** (not `Data.Response`), requiring either response embedding or generalizing `WireHistory`/`WireExec`/`Data.TypedExec` over `Resp`; `Data.HyperLogLog.atomic` additionally requires `sparseMaxBytes` config | Explicitly blocked on a `Response`-generalization or embedding seam; do not bundle with Phase 4. |
| **Deliverable A3 (Distinct track) — `Trace.Typed` VM expansion** | Extend `Trace.Typed.run` (#6244) beyond its current 2 decoded commands (`HGETALL`, counted `SPOP`) to deterministic + relational handlers on `Data.Store` | Existing `Trace.Typed` witness framework ([TypedDemo.lean](../../../tools/redis-trace/TypedDemo.lean)); distinct from A2 wire/argv decoders | Keep separate from A2 wire phases; no code changes in this docs-only phase. |
| **Pure-data sequential slices (outside wire routing)** | Sorted-set ranges (`zset-local` 9/33 → 19/33); HLL `PFCOUNT`/`PFMERGE` (`hll` 1/3 → 3/3); `HSCAN` (`scan` 0/4); `DBSIZE`/`KEYS`/`RANDOMKEY` (`keyspace-local` 8/13 → 13/13); stream generated IDs & `XTRIM` (`stream-data` 5/14); `lists-blocking` unification; residual expiry-free forms (`hincrbyfloat`, `incrbyfloat`, `delex`, `digest`, `set` `IFDEQ`/`IFDNE`, `msetex`, `bitrangeintarray`) | Sorted-set ranges need **0** new store/clock/glob primitives; `PFCOUNT` needs header-cache mutation modeling; `HSCAN` needs binary glob; `DBSIZE`/`KEYS`/`RANDOMKEY` need a **finite DB0 domain** on `Data.Store` (touching all 14 shards); `XADD *`/IDMP need clock + producer state | Pure-data queue expansion remains independent of A2 wire routing. |

### Large residual gaps requiring dedicated additional budget

1. **Unified Clock, Key/Field/Member Expiry, and Eviction on `Data.Store`:** Bridging legacy `Lifetime.Expiry`/`TimedSession`/`TimedWatch`, `Data.Hash.Deadlines`/`CountedDeadlines`, and unmodeled set-member expiry (`set-expiry`, 9 entries) + `TIME` + active/passive sweep onto `Data.Store` (including `SET`/`GETEX`/`MSETEX`/`HSETEX`/`HGETEX`/`SMOVE` TTL interactions and `maxmemory` eviction).
2. **Protocol, RESP3, Response Encoding, and `Servers.Tcp` Transport:** RESP3 request/response types and encoders, `*0`/`*-1`, command-table dispatch & ACL/protected-mode/OOM guards, embedded-NUL option quirks, and TCP stream/pipelining integration.
3. **Stateful/Blocking & Multi-Key Server Subsystems:** `stream-groups` (16 entries: consumer groups, PEL, `XREADGROUP`, `XACK`, `XAUTOCLAIM`), `zset-blocking` (4) + `lists-blocking` (6) unified on `Data.Store`, `geo` (10), `scan` (4), `sort` (2), `serialization` (`DUMP`/`RESTORE`/`MIGRATE`, 3), `hash-import` (5), `connection`/`metadata`/`cross-db` (36), and **182** unqueued admin/ACL/module/debug entries.
4. **Distributed Systems, Scripting, and Persistence:** Multi-slot Cluster reconfiguration/failover/replicas (`READONLY`), multi-replica `WAIT`/`WAITAOF` quorums, Sentinel leader election (22 exclusive entries), general Lua VM/`EVALSHA`/Functions (`FCALL`/`FUNCTION`), and RDB/AOF file format & rewrite semantics.
5. **Bundled Modules, Vector Sets, and Upstream C Refinement:** **225** bundled-module entries (RedisBloom 52, RediSearch 125, RedisJSON 25, RedisTimeSeries 23), **13** in-tree vector-set entries, native Roaring bitmaps (`bitmap-default-roaring yes`), and C-implementation refinement proofs (currently **0 / 148**).
