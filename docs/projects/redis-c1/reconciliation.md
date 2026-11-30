# Redis C1 coverage reconciliation (post-#6439 / #6459 / #6480)

Reconciles the pinned Redis Open Source **8.12.0 GA** baseline ([reference.json](reference.json), [inventory.json](inventory.json), [coverage.toml](coverage.toml)) against `origin/main` (`b5acfa25cf`) after cumulative A2 Phases 4–6 merged on top of the [#6425](https://github.com/hiloopai/silmaril-lean/pull/6425) reconciliation (`ecdc29dfb0`):

- **A2 Phase 4 — [#6439](https://github.com/hiloopai/silmaril-lean/pull/6439)** (`BitmapArgv.Extended`, `WireHistory.Bitmaps.Extended`, `WireExec.Bitmaps.Extended`): dense `BITPOS` and `BITOP` (+2 first-byte routes, +13 argv shapes).
- **A2 Phase 5 — [#6459](https://github.com/hiloopai/silmaril-lean/pull/6459)** (`SortedSetArgv`, `WireHistory.SortedSets`, `WireExec.SortedSets`): score-free sorted sets `ZCARD`/`ZREM`/`ZRANK`/`ZREVRANK`/`ZRANGE` (+5 first-byte routes, +6 argv shapes).
- **A2 Phase 6 — [#6480](https://github.com/hiloopai/silmaril-lean/pull/6480)** (`StreamArgv`, `WireHistory.Streams`, `WireExec.Streams`): bounded explicit-ID streams `XADD`/`XLEN`/`XDEL`/`XRANGE`/`XREVRANGE` (+5 first-byte routes, +7 argv shapes).

For the layer-by-layer architecture, consistency taxonomy (`SCOrder` vs. real-time `concurrent`, `Transaction`/`Script`, `Lifetime`/`TimedWatch`, `Replication`/`Ack`/`Recovery`), and baseline composition narrative, see [experimental/architecture-and-coverage.md](experimental/architecture-and-coverage.md) (recorded at `a5d72da9e9b3db36652f44ec875b54abded27368`, [#6151](https://github.com/hiloopai/silmaril-lean/pull/6151)). This document supersedes the #6151, #6294, and #6425 coverage snapshots and records every slice landed through #6480. Earlier baseline counts such as `44/41` or `245/286` refer only to commit `6ad0931ba1`, before counted expiry-free hashes ([data-bindings-hash-counted.toml](data-bindings-hash-counted.toml)), packed bitfields ([data-bindings-packed-bitfields.toml](data-bindings-packed-bitfields.toml)), LCS ([data-bindings-lcs.toml](data-bindings-lcs.toml)), and the subsequent data shards landed; treat old blanket tickets for those families as stale and consult the exact form boundaries in their landed shards.

---

## 1. Reproducible pins, audited source SHAs, and verification commands

| Artifact | Pinned identity | Source / Exact-head CI |
| --- | --- | --- |
| **Silmaril `origin/main` snapshot** | `b5acfa25cf8bdb7b0c2d6f5cbd7b93ab0e9e21f5` | `git rev-parse HEAD` |
| **Prior reconciliation (#6425)** | head `7769962455e37269096f0cd3319c85689a8a1fdb`, merge `749f2bc66c0091210a6d42c0554e0e2d53a18782` (audited `ecdc29dfb0`: #6305 `a79cd60c5a`, #6349 `a9fdcba018`, #6379 `06d221a45e`, #6404 `734c763e34`) | [PR #6425](https://github.com/hiloopai/silmaril-lean/pull/6425) |
| **A2 Phase 4 (#6439 — dense BITPOS/BITOP)** | head `4ff1987494039864d813263c38ced831dbe1a471`, merge `3ac4971f2be51ae14923e35cfec004cdb1bc60bf` | [PR #6439](https://github.com/hiloopai/silmaril-lean/pull/6439) · [Exact-head CI run 46479670882](https://github.com/hiloopai/silmaril-lean/actions/runs/46479670882) (`CI`, `lean / check on prove`, `helpers / helpers` all `success`) |
| **A2 Phase 5 (#6459 — score-free sorted sets)** | head `088f6fe1054e1776e23c127638a0a4583dfb1fb3`, merge `9e296b8fa406c01437ce18313895e1d2ed528930` | [PR #6459](https://github.com/hiloopai/silmaril-lean/pull/6459) · [Exact-head CI run 46485268562](https://github.com/hiloopai/silmaril-lean/actions/runs/46485268562) (`CI`, `lean / check on prove`, `helpers / helpers` all `success`) |
| **A2 Phase 6 (#6480 — bounded explicit-ID streams)** | head `666af8f28774413db7da8ca09b6970b77807802c`, merge `b5acfa25cf8bdb7b0c2d6f5cbd7b93ab0e9e21f5` | [PR #6480](https://github.com/hiloopai/silmaril-lean/pull/6480) · [Exact-head CI run 46491168901](https://github.com/hiloopai/silmaril-lean/actions/runs/46491168901) (`CI`, `lean / check on prove`, `helpers / helpers` all `success`) |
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

`reconcile_sequential.py --ref HEAD` runs in `validation.mode = "static_link_check"` (`lean_executed = false`, `differential_executed = false`, `upstream_probes_executed = false`). Full registry regeneration (`generate_inventory.py --check`) and live differential/probe scripts additionally require the pinned `redis/redis` `8.12.0` checkout and Docker (`linux/amd64`, `--network host`). For the A1/A2 Lean kernel checks, axiom audits, and pinned Redis `8.12.0` differentials, see the exact commands in [wire-string-exec.md](experimental/wire-string-exec.md), [wire-foundation.md](experimental/wire-foundation.md), [wire-keyspace.md](experimental/wire-keyspace.md), [wire-bitmaps.md](experimental/wire-bitmaps.md), [wire-bitmaps-extended.md](experimental/wire-bitmaps-extended.md), [wire-sorted-sets.md](experimental/wire-sorted-sets.md), and [wire-streams.md](experimental/wire-streams.md).

---

## 2. Explicit denominators, accounting, and non-enumerable forms

Do not conflate **registry rows**, **top-level roots**, **subcommands**, **unique command names**, **argv shapes**, **mode controls** (`MULTI`/`EXEC`), **request/storage encodings**, **test/fixture case counts**, and **modeled form records**.

- **Unique command names vs. argv shapes vs. controls vs. encodings vs. tests:**
  - One command name can have multiple argv shapes: `BitmapArgv.Extended` (#6439) adds **2** command names (`bitpos`, `bitop`) and **13** argv shapes (5 `BITPOS` patterns + 8 `BITOP` operator patterns); `SortedSetArgv` (#6459) adds **5** command names and **6** argv shapes (`ZRANGE` has 2: forward and `REV`); `StreamArgv` (#6480) adds **5** command names and **7** argv shapes (`XRANGE` and `XREVRANGE` each have 2: without/with `COUNT`).
  - `MULTI` and `EXEC` are **2 transaction mode controls** in `WireExec`, counted in clean-EXEC totals (**93**) and excluded from unbatched data totals (**91**).
  - Request wire encodings remain **2** (`inline` + RESP2 `multibulk`, `added_frame_encodings = 0` across all A2 phases). Storage-encoding test matrices (`listpack` vs. `btree` in #6459; `stream-node-max-entries` 100 vs. 1 in #6480) and differential pipeline/reply counts measure **empirical test coverage**, not additional commands.
- **Overlapped routes (never double-count stacked routers):**
  - Stacked `WireHistory.routeWith` routers delegate unselected names down the chain while selected names own both successes and rejections. Across all `List Bytes` routers on `main`:
    - Legacy `Syntax.parse` (**5** names: `get`, `set`, `del`, `lpush`, `lpop`) is completely subsumed inside the cumulative mixed router (`lpush`/`lpop` via `ListArgv`; `get`/`del`/plain `set` via `FoundationArgv`; optioned `set` via `StringArgv`).
    - `FoundationArgv` adds **9** forms / **8** distinct mixed names (plain `SET` overlaps `StringArgv`) and **6** first-byte-route names (`append`, `strlen`, `getrange`, `setrange`, `mget`, `mset`; `get`, `del`, `set` already had legacy `Syntax` routes).
    - All later phases (`KeyspaceArgv` 7, `BitmapArgv` 3, `BitmapArgv.Extended` 2, `SortedSetArgv` 5, `StreamArgv` 5) are pairwise disjoint from each other and from earlier routers, yielding **91** unique unbatched data command names (`18 List + 14 Hash + 18 Set + 11 String + 8 Foundation-non-SET + 7 Keyspace + 3 Bitmap + 2 BitmapExtended + 5 SortedSet + 5 Stream = 91`), **93** wired names with `MULTI`/`EXEC`, and **105** raw `List Bytes` parser names with the **12** unwired names (`Session.parse` 3 + `Lifetime.Expiry.parse` 9).
- **Modeled form records vs. registry entries:** Two entries (`lpop`, `set`) appear in two reconciled sequential shards, and `COMMAND INFO` does not enumerate optional flag combinations or handler-parsed subforms. `reconcile_sequential.py` counts **recipe/shard declarations and registry-entry links**, not exhaustive legal syntax.

### 2.1 Shard discovery and ledger schema variants

- **Alternate shard naming:** `reconcile_sequential.py` discovers every `docs/projects/redis-c1/*.toml` file whose name contains `"-bindings"`. That matches **13** `data-bindings*.toml` files plus **`sorted-set-bindings.toml`** (14 shards total).
- **Schema and ledger variants:**
  - `data-bindings-bitmaps.toml` omits the per-form `coverage` field on all 5 records (dense-only with `bitmap-default-roaring no`), whereas the other 13 shards assign `full`, `partial`, or `relational`.
  - Gap sections across shards use four accepted keys (`deferred`, `remaining`, `gaps` mapped to `open`; `excluded` mapped to `excluded`), and queue links vary across `batch` (integer), `queue` (fragment path), `queue_batch` (string), or omitted.
  - Non-reconciled shards outside `reconcile_sequential.py` vary between `upstream_refinement = "unproved"` and `implementation_refinement = "unproved"`, and between `[[form]]`, `[form.<cmd>]`, and `[forms.<cmd>]`; [experimental/hash-field-deadlines.md](experimental/hash-field-deadlines.md) (#6142) has no companion `.toml` shard.
  - Relative-path convention in `experimental/wire-*.toml`: `wire-foundation.toml` through `wire-bitmaps-extended.toml` use `../`-prefixed paths (`../inventory.json`, `../data-bindings-*.toml`) relative to `experimental/`, whereas `wire-sorted-sets.toml` and `wire-streams.toml` store paths relative to `docs/projects/redis-c1/` (`inventory.json`, `sorted-set-bindings.toml`, `data-bindings-streams.toml`) as consumed by `check_wire_sorted_sets.py` and `check_wire_streams.py` (`C1 / shard[...]`).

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
  - Dense bitmaps (`getbit`, `setbit`, `bitcount`, `bitpos`, `bitop`) are now **5 / 5** framed via `BitmapArgv` (#6404) + `BitmapArgv.Extended` (#6439), but strictly under `bitmap-default-roaring no` (excluding native Roaring bitmaps, `bitfield`/`bitfield_ro` wire routing, `bitrangeintarray`, and source-only `bitconvert`/`bitroarop`).
  - Sorted sets (`SortedSetArgv`, #6459) frame **5 / 9** typed `Data.SortedSets` entries (`zcard`, `zrem`, `zrank`, `zrevrank`, `zrange` rank-only / `REV` only); scores are seeded in fixture setup or initial typed store, with **no** score lexical grammar, **no** score-bearing replies (`WITHSCORE`/`WITHSCORES`), **no** `BYSCORE`/`BYLEX`/`LIMIT`, and `zadd`/`zcount`/`zmscore`/`zscore` remaining typed-only.
  - Streams (`StreamArgv`, #6480) frame **5 / 5** typed `Data.Stream` entries (`xadd`, `xlen`, `xdel`, `xrange`, `xrevrange`), but `xadd` admits explicit canonical `ms-seq` IDs only (excluding `*`, `ms-*`, `NOMKSTREAM`, `MAXLEN`/`MINID`, `LIMIT`, reference policies, and `IDMP`/`IDMPAUTO`), ranges admit inclusive full IDs or `-`/`+` with at most one `COUNT` (excluding short/exclusive IDs and repeated `COUNT`), and the typed store models live entries + `last-generated ID` only (whereas `entries-added`, `max-deleted-entry-id`, `recorded-first-entry-id`, and empty group lists are empirical Redis fixture assertions via `XINFO STREAM`, not typed state).
  - `getex` models option-free `GETEX key` only and excludes `EX`/`PX`/`EXAT`/`PXAT`/`PERSIST`.
  - `pfadd` covers 1 of 3 `hll` entries (`pfcount`, `pfmerge` unmodeled; `pfdebug`/`pfselftest` unmodeled).
  - `client|unblock` is the only modeled `CLIENT` subcommand (1 of 20+ registered `client|*` entries), and only for `ERROR` in `BlockingLists`.

---

## 3. Coverage separated by verification layer

Each layer carries a different claim. Never sum overlapping shards across layers. All post-main counts below are independently verified from the landed Lean modules and `reconcile_sequential.py` on `origin/main` (`b5acfa25cf`) against the prior [#6425](https://github.com/hiloopai/silmaril-lean/pull/6425) reconciliation (`ecdc29dfb0`).

| Layer | Prior #6425 baseline (`ecdc29dfb0`) | Current `main` (`b5acfa25cf`, denom = **468**) | Exact scope & deduplicated union accounting |
| --- | ---: | ---: | --- |
| **1. Formal model (all Lean slices)** | **148** | **148** | Unchanged (`0` new typed `Data.Store` commands in #6439/#6459/#6480). Independently recounted deduplicated union of **111** entries in 14 reconciled `Data.Store` shards + **37** disjoint entries appearing only in non-sequential/legacy/deadline/cluster/pubsub/script/session/tx/replication slices (`BlockingLists` 3, `Lifetime.Expiry` 9, `Data.Hash.Deadlines` 9, `Session` 3, `Transaction`/`Watch` 5, `PubSub`/`Pattern` 5, `Script` 1, `Cluster.Migration` 1, `Replication.Ack` 1; 147 top-level + 1 subcommand `client\|unblock`). **Counts entries with at least one formal slice, not full entry semantics.** **320** visible `standalone-core` entries (+ 225 bundled-module, 22 Sentinel-only, 3 source-only) have **no** Lean model. |
| **1a. Sequential `Data.Store` shards** (`reconcile_sequential.py`) | **111** (138 forms) | **111** (138 forms) | Unchanged (111 of 286 queued; 175 queued + 182 unqueued = 357 unlinked). **138** modeled form records across **14** shards: **74** `full`, **53** `partial`, **6** `relational`, **5** dense-bitmap forms omitting explicit `coverage` (`bitmap-default-roaring no`). Entry breakdown: **67** `full`-only, **33** `partial`-only, **4** `relational`-only, **2** mixed `full`+`partial` (`spop`, `srandmember`), **5** omitted-`coverage`. **44** form records declare local exclusions; **94** entries have explicit gap records. |
| **2. Raw argv grammar** (`List Bytes` parsers) | **93** | **105** (+12) | **93** entries wired to `Wire.readFrame` + **12** unwired (`Session.parse`: `select`, `ping`, `echo`; `Lifetime.Expiry.parse`: 9 key-expiry commands). Adds **+12** disjoint first-byte-route names (+26 argv shapes) over #6425: **+2** `BitmapArgv.Extended` (`bitpos`, `bitop`, 13 shapes), **+5** `SortedSetArgv` (`zcard`, `zrem`, `zrank`, `zrevrank`, `zrange`, 6 shapes), **+5** `StreamArgv` (`xadd`, `xlen`, `xdel`, `xrange`, `xrevrange`, 7 shapes). Partial per entry where options/modes are excluded. |
| **3. Wire framing & drivers** (`Resp` + `Wire`) | **81** | **93** (+12) | **2** request encodings (RESP2 multibulk `Resp` + 65,536-octet inline `Wire`, 0 added) wired to **91** cumulative mixed unbatched data names + **2** `WireExec` mode controls (`multi`, `exec`). All 5 legacy `Syntax.parse` names remain subsumed inside the cumulative mixed router without double-counting. **0** RESP3 wire framing/response encoders; **0** `Servers.Tcp` transport integration. |
| **4. Typed history & clean EXEC** | **62** default decoded / **84** cumulative typed / **79** unbatched / **81** clean EXEC (**52** orig EXEC) | **62** default decoded / **98** cumulative typed / **91** unbatched / **93** clean EXEC (**52** orig EXEC) | Default `Data.AdmissibleHistory.atomic` & `Data.TypedExec`: **62** decoded entries (5 shards). Cumulative `WireHistory.Streams.Request` / `WireExec.Streams`: **98** typed entries across **10** of 14 sequential shards (**91** argv-routed + **7** typed-only: `hgetex`, `hincrby`, `hrandfield`, `zadd`, `zcount`, `zmscore`, `zscore`; `bitpos`/`bitop` moved from typed-only to argv-routed in #6439). Remaining **13** entries in 4 sequential `Data.Store` shards (`Arrays` 9, `PackedBitfields` 2, `Lcs` 1, `HyperLogLog` 1) are not yet in `WireHistory.Streams.Request`. Framed cumulative profile: **91** mixed unbatched / **93** mixed clean EXEC incl. `MULTI`/`EXEC` (all earlier profiles preserved backward-compatibly; see §4.2). |
| **5. Runnable VM** | **5** legacy / **2** typed | **5** legacy / **2** typed | Unchanged (A3 VM remains distinct). `Trace.run` ([tools/redis-trace/Demo.lean](../../../tools/redis-trace/Demo.lean)): 5 legacy core commands, deterministic real-time linearizability. `Trace.Typed.run` ([tools/redis-trace/TypedDemo.lean](../../../tools/redis-trace/TypedDemo.lean), #6244): **2** decoded commands (`hgetall`, counted `spop`), relational choice-trace SC replay. |
| **6. Empirical comparison** (Redis `8.12.0` container) | **138 / 138** seq + slices (+4 A1/A2 wire differentials) | **138 / 138** seq + slices (+7 A1/A2 wire differentials) | **111** per-form differential samples + **27** shard-fixture-only (`0` undeclared) across 14 `tests/servers/redis-data/check*.py` runners; **16** targeted RESP3 probe cases ([sequential-probes.json](experimental/sequential-probes.json)); plus finite Redis `8.12.0` differentials for A1 + A2 Phases 1–6 (`check_wire_string_exec.py`, `check_wire_foundation.py`, `check_wire_keyspace.py`, `check_wire_bitmaps.py`, `check_wire_bitmaps_extended.py`, `check_wire_sorted_sets.py`, `check_wire_streams.py`) and earlier slices. Finite empirical comparison only — not full Redis. |
| **7. Upstream C refinement** | **0 / 148** | **0 / 148** (**0 / 138** forms) | **Unproved everywhere.** Every shard declares `upstream_refinement = "unproved"` (or `implementation_refinement = "unproved"`). |

---

## 4. Reconciling #6425 with A2 Phases 4–6 (#6439, #6459, #6480)

Three cumulative A2 PRs merged on top of #6425 (`ecdc29dfb0`), adding **+12** first-byte routes, **+26** argv shapes, and **+14** typed entries to the cumulative `Request` union (`84 → 98`), with **0** new typed `Data.Store` commands, **0** new request encodings, and **0** changes to `Trace.Typed` (A3):

| PR (head / merge SHA & CI) | Phase & Lean namespaces | Admitted forms, shapes & count deltas | Narrow exclusions & boundary diagnostics | Evidence links (doc, shard, theorems, axioms, differential) |
| --- | --- | --- | --- | --- |
| **[#6439](https://github.com/hiloopai/silmaril-lean/pull/6439)** (`4ff1987494` / `3ac4971f2b`, [CI 46479670882](https://github.com/hiloopai/silmaril-lean/actions/runs/46479670882)) | **A2 Phase 4** — `BitmapArgv.Extended`, `WireHistory.Bitmaps.Extended`, `WireExec.Bitmaps.Extended` | Adds **2** dense-bitmap names (**13** argv shapes: 5 `BITPOS` + 8 `BITOP` operators `AND`/`OR`/`XOR`/`NOT`/`DIFF`/`DIFF1`/`ANDOR`/`ONE`), completing **5 / 5** `Data.Bitmaps` entries under `bitmap-default-roaring no`. Mixed unbatched **79 → 81**; clean EXEC **81 → 83**; raw argv **93 → 95**; cumulative typed stays **84** (`bitpos`/`bitop` were already in `Data.Bitmaps.Command`). | Dense-only (`bitmap-default-roaring no`); diagnostics `wrongArity`, `bitInteger`, `rangeInteger`, `posSyntax`, `opSyntax`, `sourceCount`. Canonical signed LP64 numerals (non-0/1 canonical bit value reaches typed domain check). Excludes Roaring, `BITFIELD`/`BITFIELD_RO`, `BITRANGEINTARRAY`, `BITCONVERT`/`BITROAROP`, NUL-suffixed unit/operator tokens, malformed queued argv (Redis queues excess-source `BITOP NOT` and errors at EXEC; scoped model rejects at admission), expiry/timing, `WATCH`/`DISCARD`/dirty tx, RESP3/response encoding/transport/VM. | [wire-bitmaps-extended.md](experimental/wire-bitmaps-extended.md), [wire-bitmaps-extended.toml](experimental/wire-bitmaps-extended.toml), [Argv Thms](../../../Silmaril/Servers/Redis/BitmapArgv/Extended/Thms.lean), [History Thms](../../../Silmaril/Servers/Redis/WireHistory/Bitmaps/Extended/Thms.lean), [EXEC Thms](../../../Silmaril/Servers/Redis/WireExec/Bitmaps/Extended/Thms.lean), [Checks](../../../Silmaril/Servers/Redis/WireExec/Bitmaps/Extended/Checks.lean), [WireBitmapsExtendedAxioms.lean](../../../tests/servers/redis-data/WireBitmapsExtendedAxioms.lean), [check_wire_bitmaps_extended.py](../../../tests/servers/redis-data/check_wire_bitmaps_extended.py) |
| **[#6459](https://github.com/hiloopai/silmaril-lean/pull/6459)** (`088f6fe105` / `9e296b8fa4`, [CI 46485268562](https://github.com/hiloopai/silmaril-lean/actions/runs/46485268562)) | **A2 Phase 5** — `SortedSetArgv`, `WireHistory.SortedSets`, `WireExec.SortedSets` | Adds **5** score-free sorted-set names (**6** argv shapes): `ZCARD key`, `ZREM key member [member ...]`, `ZRANK key member`, `ZREVRANK key member`, `ZRANGE key start stop [REV]`. Mixed unbatched **81 → 86**; clean EXEC **83 → 88**; raw argv **95 → 100**; cumulative typed **84 → 93** (+9 `Data.SortedSets.Command`: 5 routed + 4 typed-only `zadd`/`zcount`/`zmscore`/`zscore`). | Scores are seeded in fixture setup (`ZADD`) or initial typed store; **no** score lexical grammar and **no** score-bearing replies (`WITHSCORE`/`WITHSCORES`). Diagnostics `wrongArity`, `rangeOptions`, `rangeInteger` (rank options checked before LP64 endpoints). Excludes `ZADD`/`ZCOUNT`/`ZMSCORE`/`ZSCORE` byte routes, `BYSCORE`/`BYLEX`/`LIMIT`, duplicate `REV`, NUL-suffixed options, noncanonical/overflowing LP64 endpoints, excluded `ZRANK ... WITHSCORE` queues, expiry/timing, `WATCH`/`DISCARD`/dirty tx, RESP3/response encoding/transport/VM. | [wire-sorted-sets.md](experimental/wire-sorted-sets.md), [wire-sorted-sets.toml](experimental/wire-sorted-sets.toml), [Argv Thms](../../../Silmaril/Servers/Redis/SortedSetArgv/Thms.lean), [History Thms](../../../Silmaril/Servers/Redis/WireHistory/SortedSets/Thms.lean), [EXEC Thms](../../../Silmaril/Servers/Redis/WireExec/SortedSets/Thms.lean), [Checks](../../../Silmaril/Servers/Redis/WireExec/SortedSets/Checks.lean), [WireSortedSetsAxioms.lean](../../../tests/servers/redis-data/WireSortedSetsAxioms.lean), [check_wire_sorted_sets.py](../../../tests/servers/redis-data/check_wire_sorted_sets.py) |
| **[#6480](https://github.com/hiloopai/silmaril-lean/pull/6480)** (`666af8f287` / `b5acfa25cf`, [CI 46491168901](https://github.com/hiloopai/silmaril-lean/actions/runs/46491168901)) | **A2 Phase 6** — `StreamArgv`, `WireHistory.Streams`, `WireExec.Streams` | Adds **5** bounded explicit-ID stream names (**7** argv shapes): `XADD key ms-seq field value [field value ...]`, `XLEN key`, `XDEL key ms-seq [ms-seq ...]`, `XRANGE key low high [COUNT count]`, `XREVRANGE key high low [COUNT count]`, completing **5 / 5** `Data.Stream` entries. Mixed unbatched **86 → 91**; clean EXEC **88 → 93**; raw argv **100 → 105**; cumulative typed **93 → 98** (+5 `Data.Stream.Command`). | Explicit canonical `UInt64` `ms-seq` pairs only (`XADD 0-0` reaches typed reserved-ID error; 1 GiB `XADD` field/value payload guard); inclusive full IDs or `-`/`+` sentinels with at most one canonical signed LP64 `COUNT`. Diagnostics `wrongArity`, `invalidID`, `entryTooLarge`, `rangeOptions`, `rangeInteger`. Excludes `*`/`ms-*`, `NOMKSTREAM`, `MAXLEN`/`MINID`, `LIMIT`, `KEEPREF`/`DELREF`/`ACKED`, `IDMP`/`IDMPAUTO`, short/exclusive/noncanonical/overflowing IDs, repeated `COUNT`, other stream commands (`XINFO`/`XTRIM`/groups/reads). Typed store models live entries + `last-generated ID` only (extra `XINFO STREAM` metadata is empirical fixture assertion only). Excludes expiry/timing, `WATCH`/`DISCARD`/dirty tx, RESP3/response encoding/transport/VM. | [wire-streams.md](experimental/wire-streams.md), [wire-streams.toml](experimental/wire-streams.toml), [Argv Thms](../../../Silmaril/Servers/Redis/StreamArgv/Thms.lean), [History Thms](../../../Silmaril/Servers/Redis/WireHistory/Streams/Thms.lean), [EXEC Thms](../../../Silmaril/Servers/Redis/WireExec/Streams/Thms.lean), [Checks](../../../Silmaril/Servers/Redis/WireExec/Streams/Checks.lean), [WireStreamsAxioms.lean](../../../tests/servers/redis-data/WireStreamsAxioms.lean), [check_wire_streams.py](../../../tests/servers/redis-data/check_wire_streams.py) |

*(Prior A1 & A2 Phases 1–3 landed before #6425 remain unchanged: **A1 #6305** `a79cd60c5a` `WireExec.Strings` [wire-string-exec.md](experimental/wire-string-exec.md); **A2 Phase 1 #6349** `a9fdcba018` `FoundationArgv`/`WireExec.Foundation` [wire-foundation.md](experimental/wire-foundation.md); **A2 Phase 2 #6379** `06d221a45e` `KeyspaceArgv`/`WireExec.Keyspace` [wire-keyspace.md](experimental/wire-keyspace.md); **A2 Phase 3 #6404** `734c763e34` `BitmapArgv`/`WireExec.Bitmaps` [wire-bitmaps.md](experimental/wire-bitmaps.md).)*

### 4.1 Shared parser, handler, and replay seams

Every cumulative A2 phase plugs into the same parameterized architecture without duplicating framing, scheduling, or transaction proofs:

- **Framing & lexical/argv reuse:** All phases share `Wire.readFrame` (RESP2 multibulk + 65,536-octet inline). `BitmapArgv.Extended` reuses `ListArgv.signed?`, `ListArgv.Keyword`, and `BitmapArgv.readUnit`. `SortedSetArgv` reuses `ListArgv.signed?` and `ListArgv.Keyword` (`REV`). `StreamArgv` reuses `Resp.Grammar.isDigit`/`decimalValue` for canonical `UInt64` `ms-seq` components, `ListArgv.signed?`/`Keyword` (`COUNT`), and `StringArgv.Internal.readPairs` for `XADD` field/value pairs with a 1 GiB payload guard (`maxEntryBytes = 1073741824`).
- **Router & handler composition:** `WireHistory.routeWith` ([WireHistory/Defs.lean](../../../Silmaril/Servers/Redis/WireHistory/Defs.lean)) composes an inherited router with a disjoint `Option (Except AddedErr Added)` selector: `none` falls through while a selected route owns both its successes and its rejections. `WireHistory.decodeFrameWith` preserves the exact following byte suffix even on argv rejection. `Data.Sequential.sumAtomic` ([Data/Sequential/Defs.lean](../../../Silmaril/Servers/Redis/Data/Sequential/Defs.lean)) lifts `Data.SortedSets.atomic` and `Data.Stream.atomic` onto the inherited relational `observedStep`, preserving concrete `HGETALL` orders and correlated `SPOP` reply/store pairs.
- **Unbatched & clean EXEC replay bridge:** `WireHistory.wireReplayWith` and `WireExec.wireReplayWith` / `WireExec.wireOutcomesWith_iff` / `WireExec.replay_execWith` ([WireExec/Thms.lean](../../../Silmaril/Servers/Redis/WireExec/Thms.lean)) lift every stacked router into unbatched and clean `MULTI`/`EXEC` replay. `WireExec.Bitmaps.Extended.observer_before_or_after` extends the two-client read-only isolation theorem directly over `Bitmaps.Request`; `WireExec.SortedSets.Checks` and `WireExec.Streams.Checks` additionally witness correlated `SPOP` outcomes (`sampleCorrelation`) across both observer orders (`execBothOrders`).

### 4.2 Backward-compatible profiles vs. cumulative profile

Every earlier profile retains its exact `Request` type, theorems, and admission boundary as a backward-compatible entry point. Do not conflate narrower profiles (such as the original `WireExec` at **52**) with the cumulative `WireExec.Streams` profile (**93**):

| Profile | PR | Role | Typed `Request` union | Framed unbatched names | Framed clean EXEC names (incl. `MULTI`/`EXEC`) |
| --- | --- | --- | ---: | ---: | ---: |
| `Data.AdmissibleHistory` / `Data.TypedExec` | #6154 | Backward-compatible decoded baseline (5 shards) | **62** | — | — |
| `WireHistory` / `WireExec` | #6205 / #6226 | Backward-compatible original framed profile (`List`+`Hash`+`Set`) | **62** | **50** | **52** |
| `WireHistory.Strings` / `WireExec.Strings` | #6257 / #6305 | Backward-compatible A1 profile (+19 `StringArgv` forms) | **72** | **61** | **63** |
| `WireHistory.Foundation` / `WireExec.Foundation` | #6349 | Backward-compatible A2 Phase 1 (+9 forms / +8 mixed / +6 first byte routes) | **72** | **69** | **71** |
| `WireHistory.Keyspace` / `WireExec.Keyspace` | #6379 | Backward-compatible A2 Phase 2 (+7 keyspace routes) | **79** | **76** | **78** |
| `WireHistory.Bitmaps` / `WireExec.Bitmaps` | #6404 | Backward-compatible A2 Phase 3 (+3 dense bitmap routes / 6 shapes) | **84** | **79** | **81** |
| `WireHistory.Bitmaps.Extended` / `WireExec.Bitmaps.Extended` | #6439 | Backward-compatible A2 Phase 4 (+2 dense bitmap routes / 13 shapes) | **84** | **81** | **83** |
| `WireHistory.SortedSets` / `WireExec.SortedSets` | #6459 | Backward-compatible A2 Phase 5 (+5 score-free sorted-set routes / 6 shapes) | **93** | **86** | **88** |
| **`WireHistory.Streams` / `WireExec.Streams`** | **#6480** | **Current cumulative mixed framed profile** (+5 explicit-ID stream routes / 7 shapes) | **98** | **91** | **93** |

### 4.3 Witnessed store, reply, order evidence, and empirical boundary

- **Proved in Lean (scoped model, finite completed logs under sequential consistency with per-client order and at most one clean `MULTI`/FIFO/`EXEC` batch per client):**
  1. **Exact reply/ID/store correspondence (`wireReplay_iff`, `wireOutcomes_iff`, `replay_exec`):** Framed byte-log replay corresponds exactly to typed `Data.Store` execution, preserving exact concrete replies (including `WRONGTYPE` and admitted handler errors such as `BITPOS` bit-value error or `XADD` non-increasing ID error at their original EXEC slots), original frame/occurrence IDs, and the entire final `Data.Store`.
  2. **Phase 4 witness ([WireExec/Bitmaps/Extended/Checks.lean](../../../Silmaril/Servers/Redis/WireExec/Bitmaps/Extended/Checks.lean)):** Replays 29 data frames unbatched and in clean `EXEC` (`unbatchedReplay`, `execBothOrders`, `fixtureObserver`, `queuedSlots`, `repeatedOccurrences`, `fifoOccurrences`); repeated `SETBIT` frames occupy FIFO slots 6 and 7 returning `0` and `1`; `observer_before_or_after` fixes the exact FIFO and complete final store in both observer orders.
  3. **Phase 5 witness ([WireExec/SortedSets/Checks.lean](../../../Silmaril/Servers/Redis/WireExec/SortedSets/Checks.lean)):** Replays 26 mixed data frames (including inherited `BITOP`, `BITPOS`, and `SPOP`) unbatched and in clean `EXEC`; repeated `ZREM` frames occupy FIFO slots 13 and 14 with IDs 140 and 143 returning `1` and `0`; `sampleCorrelation` + `execBothOrders` witness both observer orders (`ZCARD` returning `5` before `EXEC` or `4` after `EXEC`) for both correlated `SPOP` outcomes.
  4. **Phase 6 witness ([WireExec/Streams/Checks.lean](../../../Silmaril/Servers/Redis/WireExec/Streams/Checks.lean)):** Replays 37 mixed data frames in both multibulk and inline encodings (`inline : Bool`, `chooseB : Bool`); identical `XDEL` frames keep original IDs 155 and 158 at FIFO slots 18 and 19 returning `3` and `0`; rejected `XADD` ID advancement at slot 21 retains ID 164 and its handler error while subsequent slots execute; `sampleCorrelation` + `execBothOrders` witness both observer orders (`XLEN` returning `0` before `EXEC` or `1` after `EXEC`) for both `SPOP` outcomes.
  5. **Rejection & suffix preservation (`rejectionBoundaries`, `framingAndExecRejection`, `excludedRoutes`):** Every phase proves rejected frames leave the exact trailing byte suffix and clean-EXEC decoders refuse queues containing excluded argv.
- **Empirically checked against pinned Redis `8.12.0` (`linux/amd64` container, `proto-max-bulk-len 1048576`):**
  - **#6439 (`check_wire_bitmaps_extended.py`):** 29 unbatched / 31 tx frame replies (29 EXEC results), 2 observer reads, whole final stores (7 present + 2 absent keys + `DBSIZE`), 19 rejected-form boundary pipelines, 1 excluded transaction.
  - **#6459 (`check_wire_sorted_sets.py`):** Across both `listpack` (128) and `btree` (0) encodings: 26 unbatched / 28 tx frame replies (26 EXEC results), 2 observer reads, whole final stores (4 present + 2 absent keys + `DBSIZE`, selecting expected store from actual `SPOP` reply), 28 two-frame boundary pipelines, 1 excluded transaction (`ZRANK ... WITHSCORE`). Logical scored maps project signed zeros as in the typed model.
  - **#6480 (`check_wire_streams.py`):** Across both `multibulk` and `inline` encodings and both `stream-node-max-entries` settings (100 and 1): 37 unbatched / 39 tx frame replies (37 EXEC results), 2 observer reads, 2 whole final stores (7 present + 1 absent key + `DBSIZE`, checking streams via `XRANGE - +` and `XINFO STREAM FULL COUNT 0`), 44 two-frame boundary pipelines, 1 excluded transaction. Extra `XINFO STREAM` metadata (`length`, `recorded-first-entry-id`, `entries-added`, `max-deleted-entry-id`, empty group list) is checked as empirical Redis fixture assertions, while the typed Lean `Data.Store` models live entries and `last-generated ID` only.
  - **Strict non-claim:** All Redis checks provide **finite differential evidence only** — **not** full Redis coverage and **not** a C-implementation refinement proof.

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

Reproduced from `reconcile_sequential.py --ref HEAD` and `check_sequential.py --counts` at `b5acfa25cf`:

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

## 7. C1 residual gaps and reasoned next bounded priorities

**Completed since #6425:** A2 Phases 4–6 (#6439 dense `BITPOS`/`BITOP`, #6459 score-free sorted sets, #6480 bounded explicit-ID streams) are landed on `main`, bringing the cumulative framed profile to **91** unbatched / **93** clean `EXEC` / **98** typed entries across **10** of the 14 sequential `Data.Store` shards.

What remains in the 14 already-modeled sequential `Data.Store` shards (total **111** entries) breaks cleanly into **20** unrouted entries:
- **7** typed-only entries already inside `WireHistory.Streams.Request`: **3** `Hash` (`hgetex`, `hincrby`, `hrandfield`) and **4** score-bearing `SortedSets` (`zadd`, `zcount`, `zmscore`, `zscore`).
- **13** entries in the remaining 4 sequential shards outside `WireHistory.Streams.Request`: `Data.Arrays` (**9**), `Data.PackedBitfields` (**2**), `Data.Lcs` (**1**), and `Data.HyperLogLog` (**1**).

### Recommended bounded incremental path (no clock/expiry, WATCH/dirty tx, RESP3, transport, or VM expansion)

1. **Recommended next high-leverage bounded PR — Sparse Arrays (`Data.Arrays`, 9 entries) via a thin `Response` / `Error` adapter:**
   - **Why it is bounded and high-leverage:** `Data.Arrays.Response` ([Data/Arrays/Defs.lean](../../../Silmaril/Servers/Redis/Data/Arrays/Defs.lean)) is `Except Data.Arrays.Error Data.Reply` — it **already** shares `Data.Store` and `Data.Reply`, differing only in its 4-constructor local `Error` (`wrongType`, `invalidIndex`, `indexOverflow`, `rangeTooLarge`). Adding a minimal response/error adapter seam (either mapping `Data.Arrays.Error` into a sum error / `Data.Error` or lifting `WireHistory`/`WireExec` over the response error type) unlocks all **9** sparse-array commands (`ARSET`, `ARMSET`, `ARGET`, `ARMGET`, `ARGETRANGE`, `ARDEL`, `ARDELRANGE`, `ARLEN`, `ARCOUNT`) in one bounded PR (lifting mixed unbatched **91 → 100**, clean EXEC **93 → 102**, cumulative typed **98 → 107**).
   - **Lexical scope:** Integer-only index decoding (canonical unsigned/LP64 index admission matching `Data.Arrays.parseIndex` and `indexLimit = 2^64 - 1`, rejecting noncanonical spellings) — **0** binary64 float parsing, **0** clock/expiry, **0** glob, and **0** new `Data.Store` types.
   - **Reuse payoff:** The same response/error adapter seam immediately unblocks the remaining local-`Response` sequential families (`Data.PackedBitfields` 2 entries, `Data.Lcs` 1 entry) as small follow-on PRs without repeating framing or `WireExec` plumbing.
2. **Alternative / parallel tight zero-adapter PR — Remaining 3 `Hash` argv routes (`HGETEX` option-free counted, `HINCRBY`, `HRANDFIELD`):**
   - Already inside `Data.AdmissibleHistory.Request` & `Data.Response` (**0** new `Request`/`Response` types, **0** adapter needed). `HGETEX`/`HINCRBY` reuse `HashArgv`'s counted-field reader and `ListArgv.signed?`; `HRANDFIELD` extends `HashArgv`'s relational sample-choice observation. Closes all 3 non-score typed-only entries (lifting unbatched **91 → 94**, clean EXEC **93 → 96**).
3. **Scoped separate PR — Score-bearing `SortedSets` decoding (`ZADD`, `ZCOUNT`, `ZMSCORE`, `ZSCORE`, plus `WITHSCORE`/`WITHSCORES`/`BYSCORE`):**
   - Keep strictly separate from sparse arrays and non-score routes. `Data.SortedSets.atomic` already uses `Data.Response` (`Data.Reply.score`), but byte-level admission requires a dedicated IEEE binary64 lexical grammar covering decimal/exponent parsing, `inf`/`-inf`, `NaN` rejection, exclusive `(` bounds, and the pinned Redis divergence between `ZADD` and score-bound parsers (documented in [sorted-set-bindings.toml](sorted-set-bindings.toml)), plus `ZADD` flag conflict grammar (`NX`/`XX`/`GT`/`LT`/`CH`/`INCR`) and explicit treatment of score-bearing reply projection vs. wire formatting (signed zeros).
4. **Small adapter follow-ups — `Data.PackedBitfields` (2), `Data.Lcs` (1), and `Data.HyperLogLog` (`PFADD`, 1):**
   - `PackedBitfields` (`BITFIELD`/`BITFIELD_RO`, dense-only) and `Lcs` (`LCS`, config-parameterized) reuse the response/error adapter seam from Sparse Arrays; `Data.HyperLogLog.atomic` already uses `Data.Response` and only needs `sparseMaxBytes` threaded into the cumulative step.

### Candidate follow-up comparison by actual shared dependencies

| Candidate scope | Exact remaining surface | Actual shared dependencies in codebase | Leverage / boundary notes |
| --- | --- | --- | --- |
| **Sparse Arrays via response adapter (Recommended high-leverage seam)** | 9 entries (`arset`, `armset`, `arget`, `armget`, `argetrange`, `ardel`, `ardelrange`, `arlen`, `arcount`) | `Data.Arrays.atomic` already uses `Data.Store` & `Data.Reply`; needs only a thin `Error`/`Response` adapter + integer index argv parser (0 float/clock/glob) | Lifts unbatched **91 → 100**, typed **98 → 107**; adapter pattern also unblocks `PackedBitfields` (2) and `Lcs` (1). |
| **Remaining 3 `Hash` argv routes (Tightest zero-adapter seam)** | 3 typed-only entries already in `Data.AdmissibleHistory.Request` (`hgetex` option-free counted, `hincrby`, `hrandfield`) | Already in `Data.AdmissibleHistory.Request` & `Data.Response`; reuses `HashArgv` + `ListArgv.signed?` + relational sample-choice observation | Closes all 3 non-score typed-only entries with 0 adapter changes. |
| **Score-bearing `SortedSets` decoding (Separate scoped PR)** | 4 typed-only entries (`zadd`, `zcount`, `zmscore`, `zscore`) + `WITHSCORE`/`WITHSCORES`/`BYSCORE` options | Already in `WireHistory.SortedSets.Request` & `Data.Response`; requires IEEE binary64 lexical parser (`strtod`/`inf`/`NaN`/`(` bounds), `ZADD` option flags, and score-reply projection boundary | Highest lexical-float complexity; keep isolated in its own PR. |
| **Remaining local-`Response` / config-parameterized sequential shards** | `PackedBitfields` (2), `Lcs` (1), `HyperLogLog` `PFADD` (1) | Reuses sparse-array `Error`/`Response` adapter (`PackedBitfields`/`Lcs`) + `config`/`sparseMaxBytes` threading (`Lcs`/`HyperLogLog`) | Completes all **111 / 111** sequential `Data.Store` entries in framed replay once combined with the three rows above. |
| **Independent proof & refinement gaps (separate from A2 wire routing)** | Upstream C refinement (**0 / 148**), encoding/representation correspondence (listpack/skiplist/B+ tree/stream listpack), and pure-data sequential queue expansion (`zset-local` ranges, `hll` `PFCOUNT`/`PFMERGE`, `stream-data` `XTRIM`, `bitmap` `BITRANGEINTARRAY`) | Independent of `WireHistory`/`WireExec` routing; pure-data `zset-local` ranges need 0 new store/clock/glob primitives, whereas `PFCOUNT` needs header-cache mutation and `DBSIZE`/`KEYS`/`RANDOMKEY` need a finite DB0 domain across all 14 shards | Keep proof/refinement and pure-data queue work decoupled from byte-router PRs. |

### Explicitly out of scope for the next bounded phase (dedicated additional budget required)

1. **Unified Clock, Key/Field/Member Expiry, and Eviction on `Data.Store`:** Bridging legacy `Lifetime.Expiry`/`TimedSession`/`TimedWatch`, `Data.Hash.Deadlines`/`CountedDeadlines`, and unmodeled set-member expiry (`set-expiry`, 9 entries) + `TIME` + active/passive sweep onto `Data.Store`, plus `XADD *`/IDMP clock/producer state.
2. **Transactions Beyond Clean EXEC (`WATCH`, `DISCARD`, Dirty/Aborted Queues):** Queued-command rejection semantics, watched-key invalidation, and aborted `EXEC` on `Data.Store`.
3. **Protocol, RESP3, Response Encoding, `Servers.Tcp` Transport, and VM Expansion (A3):** RESP3 request/response types and encoders, wire response serialization, `*0`/`*-1`, command-table dispatch & ACL/protected-mode/OOM guards, embedded-NUL option quirks, `Servers.Tcp` transport/pipelining, and `Trace.Typed` VM expansion (A3 remains an explicitly distinct track).
4. **Stateful/Blocking, Distributed, Scripting, Persistence, Modules, and Upstream C Refinement:** `stream-groups` (16), `zset-blocking` (4) + `lists-blocking` (6), `geo` (10), `scan` (4), `sort` (2), `serialization` (3), `hash-import` (5), `connection`/`metadata`/`cross-db` (36), **182** unqueued admin/ACL/module/debug entries, multi-slot Cluster/Sentinel (22 exclusive), Lua/`FCALL`, RDB/AOF, **225** bundled-module + **13** vector-set entries, native Roaring bitmaps, and C-implementation refinement (**0 / 148**).
