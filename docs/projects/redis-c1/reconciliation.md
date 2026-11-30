# Redis C1 coverage reconciliation (post-#6042 / #6257)

Reconciles the pinned Redis Open Source **8.12.0 GA** baseline ([reference.json](reference.json), [inventory.json](inventory.json), [coverage.toml](coverage.toml)) against `main` after [#6042](https://github.com/hiloopai/silmaril-lean/pull/6042) (`Data.Keyspace`) and [#6257](https://github.com/hiloopai/silmaril-lean/pull/6257) (`WireHistory.Strings`).

For the layer-by-layer architecture, consistency taxonomy (`SCOrder` vs. real-time `concurrent`, `Transaction`/`Script`, `Lifetime`/`TimedWatch`, `Replication`/`Ack`/`Recovery`), and baseline composition narrative, see [experimental/architecture-and-coverage.md](experimental/architecture-and-coverage.md) (recorded at `a5d72da9e9b3db36652f44ec875b54abded27368`, [#6151](https://github.com/hiloopai/silmaril-lean/pull/6151)). This document supersedes its coverage snapshot and records every slice landed since then. Earlier baseline counts such as `44/41` or `245/286` refer only to commit `6ad0931ba1`, before counted expiry-free hashes ([data-bindings-hash-counted.toml](data-bindings-hash-counted.toml)), packed bitfields ([data-bindings-packed-bitfields.toml](data-bindings-packed-bitfields.toml)), LCS ([data-bindings-lcs.toml](data-bindings-lcs.toml)), and the subsequent data shards landed; treat old blanket tickets for those families as stale and consult the exact form boundaries in their landed shards.

---

## 1. Reproducible pins and verification commands

| Artifact | Pinned identity | Source |
| --- | --- | --- |
| **Silmaril `main` snapshot** | `2e1b672474b9028f78d44e6b3e9a71b5f49b6984` (Merge PR #6042, on top of `3cb7f77fe2` Merge PR #6257) | `git rev-parse HEAD` |
| **Redis OSS server** | `8.12.0` GA, commit `215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`, full tarball SHA-256 `e9d9fb3a6e62960f064f5281fcb42e99692d2c420701d151fbe4327ff57e30bd` | [reference.json](reference.json) |
| **Redis documentation** | `redis/docs` commit `6a3fc1a8cfd79f58a63859f1823da66946b8b74f` | [reference.json](reference.json) |
| **Runtime container oracle** | `docker.io/library/redis@sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5` (`linux/amd64`; `docker-library-redis` `e41cf8112292226a063b81737c5478952488da76`) | [reference.json](reference.json) |
| **Bundled modules** | `redisbloom` `v8.12.0` (`2ef7405b...`), `redisearch` `v8.12.1` (`2cb41792...`), `redisjson` `v8.12.0` (`9b3b4f9e...`), `redistimeseries` `v8.12.0` (`376ff7fd...`) | [reference.json](reference.json) |

Reproduce the static schema, link, queue, and reconciliation counts from the repository root (no Docker daemon or Lean build required):

```sh
git rev-parse HEAD
python3 -B docs/projects/redis-c1/experimental/reconcile_sequential.py --ref HEAD
python3 -B docs/projects/redis-c1/experimental/check_sequential.py --counts
python3 -B docs/projects/redis-c1/experimental/test_reconcile_sequential.py
bash scripts/check-layout.sh
```

`reconcile_sequential.py --ref HEAD` runs in `validation.mode = "static_link_check"` (`lean_executed = false`, `differential_executed = false`, `upstream_probes_executed = false`). Full registry regeneration (`generate_inventory.py --check`) and live differential/probe scripts additionally require the pinned `redis/redis` `8.12.0` checkout and Docker (`linux/amd64`, `--network host`).

---

## 2. Explicit denominators, accounting, and non-enumerable forms

Do not conflate **registry rows**, **top-level roots**, **subcommands**, **modeled form records**, and **distinct command forms**. One registry entry can have multiple modeled forms, two entries (`lpop`, `set`) appear in two reconciled sequential shards, and `COMMAND INFO` does not enumerate optional flag combinations or handler-parsed subforms. In particular, `reconcile_sequential.py` counts **recipe/shard declarations and registry-entry links**, not exhaustive legal syntax.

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
  - `set` has **11** modeled form records across `data-bindings.toml` + `data-bindings-strings.toml` and **9** forms in `StringArgv`, yet still excludes `EX`/`PX`/`EXAT`/`PXAT`/`KEEPTTL`/`IFDEQ`/`IFDNE` and repeated modifiers.
  - `xadd` models explicit-ID insertion only and excludes `*`, `ms-*`, `NOMKSTREAM`, `MAXLEN`/`MINID`, and `IDMP`/`IDMPAUTO`.
  - `getex` models option-free `GETEX key` only and excludes `EX`/`PX`/`EXAT`/`PXAT`/`PERSIST`.
  - `pfadd` covers 1 of 3 `hll` entries (`pfcount`, `pfmerge` unmodeled; `pfdebug`/`pfselftest` unmodeled).
  - `client|unblock` is the only modeled `CLIENT` subcommand (1 of 20+ registered `client|*` entries), and only for `ERROR` in `BlockingLists`.
  - `bitfield`/`bitfield_ro` and dense bitmaps (`getbit`, `setbit`, `bitcount`, `bitpos`, `bitop`) exclude native Roaring bitmaps (`bitmap-default-roaring yes`).

---

## 3. Coverage separated by verification layer

Each layer carries a different claim. Never sum overlapping shards across layers.

| Layer | Visible `standalone-core` entries (denom = **468**) | Exact scope & accounting on `main` (`2e1b672474`) |
| --- | ---: | --- |
| **1. Formal model (all Lean slices)** | **148** entries with at least one modeled slice (147 top-level + 1 subcommand `client\|unblock`) | Deduplicated union of **111** entries in 14 reconciled `Data.Store` shards + **37** entries appearing only in non-sequential/legacy/deadline/cluster/pubsub/script/session/tx/replication slices. Counts entries with **at least one modeled slice, not full entry semantics**. **320** visible `standalone-core` entries (+ 225 bundled-module, 22 Sentinel-only, 3 source-only) have **no** Lean model. |
| **1a. Sequential `Data.Store` shards** (`reconcile_sequential.py`) | **111** (of 286 queued; 175 queued + 182 unqueued = 357 unlinked) | **138** modeled form records across **14** shards: **74** `full`, **53** `partial`, **6** `relational`, **5** dense-bitmap forms omitting explicit `coverage` (`bitmap-default-roaring no`). Entry breakdown: **67** `full`-only, **33** `partial`-only, **4** `relational`-only, **2** mixed `full`+`partial` (`spop`, `srandmember`), **5** omitted-`coverage`. **44** form records declare local exclusions; **94** entries have explicit gap records. |
| **2. Raw argv grammar** (`List Bytes` parsers) | **77** | **65** entries wired to `Wire.readFrame` + **12** unwired (`Session.parse`: `select`, `ping`, `echo`; `Lifetime.Expiry.parse`: 9 key-expiry commands). Partial per entry where options are excluded. |
| **3. Wire framing & drivers** (`Resp` + `Wire`) | **65** | Multibulk (`Resp`) + 65,536-octet inline (`Wire`) request framing wired to: `Driver`/`Syntax` (5 legacy core), `ListArgv` (18), `HashArgv` (14), `SetArgv` (18), `StringArgv` (11 entries / 19 forms), `WireExec` control frames (`multi`, `exec`). **0** RESP3 wire framing/response encoders; **0** `Servers.Tcp` transport integration. |
| **4. Typed history & EXEC** | **62** decoded / **61** framed unbatched / **52** framed clean EXEC | `Data.AdmissibleHistory.atomic` & `Data.TypedExec` compose **62** decoded entries (5 `Data.Store` families; SC order). `WireHistory.Strings` (#6257) frames **61** entries unbatched (50 `WireHistory` + 11 `StringArgv` / 19 forms). `WireExec` (#6226) frames **52** entries (50 `WireHistory` + `multi`/`exec`). **49** entries in the other 9 `Data.Store` shards are not yet in `AdmissibleHistory`/`TypedExec`/`WireExec`. Legacy 5-command core separately has `History`/`Blocks`/`Institution`/`Game` and `Transaction`/`SessionTransaction`/`Watch`/`TimedWatch`. |
| **5. Runnable VM** | **5** legacy real-time / **2** typed relational SC | `Trace.run` ([tools/redis-trace/Demo.lean](../../../tools/redis-trace/Demo.lean)): 5 legacy core commands, deterministic real-time linearizability. `Trace.Typed.run` ([tools/redis-trace/TypedDemo.lean](../../../tools/redis-trace/TypedDemo.lean), #6244): **2** decoded commands (`hgetall`, counted `spop`), relational choice-trace SC replay. |
| **6. Empirical comparison** (Redis `8.12.0` container) | **138 / 138** sequential form records + per-slice probes | **111** form records have per-form differential samples + **27** have shard-fixture-only declarations (`0` undeclared) across 14 `tests/servers/redis-data/check*.py` runners; **16** targeted RESP3 probe cases in [experimental/sequential-probes.json](experimental/sequential-probes.json); plus per-slice probes for argv, wire histories, EXEC, deadlines, Pub/Sub, blocking lists, scripts, Cluster, and timed session/watch. |
| **7. Upstream C refinement** | **0 / 148** entries (**0 / 138** form records) | **Unproved everywhere.** Every shard declares `upstream_refinement = "unproved"` (or `implementation_refinement = "unproved"`). |

---

## 4. Slices landed since `a5d72da9e` (#6151)

Twenty Redis PRs merged between `a5d72da9e9b3db36652f44ec875b54abded27368` and `2e1b672474b9028f78d44e6b3e9a71b5f49b6984`. `Data.Value` in [Silmaril/Servers/Redis/Data/Defs.lean](../../../Silmaril/Servers/Redis/Data/Defs.lean) now holds **7** logical types (`string`, `list`, `hash`, `memberSet`, `sortedSet`, `array`, `stream`).

### 4.1 New sequential `Data.Store` shards (growing `reconcile_sequential.py` from 7 → 14 shards, 65 → 111 entries, 83 → 138 forms)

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

### 4.2 New argv grammars, wire histories, EXEC, choice-trace VM, deadlines, Pub/Sub, and Cluster slices

| PR | Slice / Lean namespace | Companion doc & shard | Layer & key boundary |
| --- | --- | --- | --- |
| **#6142** | Hash-field deadlines (`Data.Hash.Deadlines`) | [experimental/hash-field-deadlines.md](experimental/hash-field-deadlines.md) | Decoded 10-command listpack hash deadline model (`HEXPIRE`..`HPERSIST` + `HGET`); no active sweep, no separate `.toml` shard. |
| **#6148** | Single-slot Cluster migration (`Cluster.Migration`) | [experimental/slot-migration.md](experimental/slot-migration.md), [slot-migration.toml](experimental/slot-migration.toml) | Extends `Cluster` 5-command core with `ASK`, one-shot `ASKING`, `TRYAGAIN`. |
| **#6154** | Clean typed EXEC (`Data.TypedExec`) | [experimental/typed-exec.md](experimental/typed-exec.md), [typed-exec.toml](experimental/typed-exec.toml) | Preflight-admitted clean EXEC FIFO over `Data.AdmissibleHistory.atomic` (62 entries); excludes `MULTI`/`DISCARD`/`WATCH`/dirty queues. |
| **#6163** | Pattern Pub/Sub (`PubSub.Pattern`) | [pattern-pubsub.md](pattern-pubsub.md), [pattern-pubsub-coverage.toml](pattern-pubsub-coverage.toml) | Extends direct `PubSub` with `PSUBSCRIBE`/`PUNSUBSCRIBE`, pinned byte-glob subset, and combined delivery counts. |
| **#6166** | Counted hash deadlines (`Data.Hash.CountedDeadlines`) | [experimental/counted-hash-deadlines.md](experimental/counted-hash-deadlines.md), [counted-hash-deadlines.toml](experimental/counted-hash-deadlines.toml) | Decoded `HGETEX` (`PERSIST`/`PXAT`) and `HSETEX` (`KEEPTTL`/`PXAT`) on listpack hashes. |
| **#6186** | Hash + counted-hash argv (`HashArgv`) | [experimental/hash-argv.md](experimental/hash-argv.md), [hash-argv-coverage.toml](experimental/hash-argv-coverage.toml) | `Wire` + argv decoder for 14 hash/counted-hash entries (excludes `hgetex`, `hincrby`, `hincrbyfloat`, `hrandfield`, field deadlines). |
| **#6193** | Set argv (`SetArgv`) | [experimental/set-argv.md](experimental/set-argv.md), [set-argv-coverage.toml](experimental/set-argv-coverage.toml) | `Wire` + argv decoder for 18 set entries (excludes `SUNIONCARD APPROX`, `SSCAN`, set-member expiry). |
| **#6205** | Mixed framed wire histories (`WireHistory`) | [experimental/wire-admissible-histories.md](experimental/wire-admissible-histories.md), [wire-admissible-histories.toml](experimental/wire-admissible-histories.toml) | Framed unbatched SC histories composing `ListArgv` (18) + `HashArgv` (14) + `SetArgv` (18) = **50** entries. |
| **#6215** | Binary string argv (`StringArgv`) | [experimental/string-argv.md](experimental/string-argv.md), [string-argv-coverage.toml](experimental/string-argv-coverage.toml) | `Wire` + argv decoder for **19 forms** across **11** string entries (`getdel`, `setnx`, `msetnx`, `getset`, `getex` option-free, `substr`, 9 `set` conditional/GET forms, `incr`, `decr`, `incrby`, `decrby`). |
| **#6226** | Clean framed EXEC (`WireExec`) | [experimental/wire-exec.md](experimental/wire-exec.md), [wire-exec.toml](experimental/wire-exec.toml) | Framed `MULTI` + FIFO + `EXEC` over `WireHistory` (50 data + 2 control = **52** entries); excludes `StringArgv`. |
| **#6244** | Typed choice-trace VM (`Trace.Typed`) | [experimental/typed-choice-trace.md](experimental/typed-choice-trace.md), [typed-choice-trace.toml](experimental/typed-choice-trace.toml) | Executable relational SC replay VM for **2** decoded commands (`HGETALL`, counted `SPOP`) with explicit order/sample witnesses ([TypedDemo.lean](../../../tools/redis-trace/TypedDemo.lean)). |
| **#6257** | Binary string wire histories (`WireHistory.Strings`) | [experimental/wire-string-histories.md](experimental/wire-string-histories.md), [wire-string-histories.toml](experimental/wire-string-histories.toml) | Extends unbatched `WireHistory` with all **19** `StringArgv` forms (**61** entries total); `names_disjoint`, `wireReplay_iff`, `wireOutcomes_iff`. |

---

## 5. Critical architectural distinction: `WireHistory.Strings` (19-form unbatched) vs. narrower clean `WireExec`

Do not treat `WireHistory.Strings` (#6257) and `WireExec` (#6226) as sharing one command surface:

| Dimension | Unbatched string wire histories (`WireHistory.Strings`, #6257) | Clean framed EXEC (`WireExec`, #6226) & `Data.TypedExec` (#6154) |
| --- | --- | --- |
| **Framed command surface** | **61 entries**: `ListArgv` (18) + `HashArgv` (14) + `SetArgv` (18) + `StringArgv` (**11 entries / 19 forms**). | **52 entries** (`WireExec`): `ListArgv` (18) + `HashArgv` (14) + `SetArgv` (18) + `MULTI` + `EXEC`. (`Data.TypedExec` has **62** decoded entries.) |
| **Why `StringArgv` is excluded from `WireExec`** | Uses `Sum WireHistory.Request Data.Strings.Command` and `Data.Strings.step` over `Data.Store` for unbatched client logs only. | `Data.TypedExec` and `WireExec` fix `Data.AdmissibleHistory.Request` / `WireHistory.Request` in their FIFO log and queued-occurrence proofs; admitting `Data.Strings.Command` (or any other new `Data.Store` family) requires generalizing those request interfaces. |
| **Shared omissions** | Both exclude plain `SET`, `GET`, `DEL`, `APPEND`, `STRLEN`, `GETRANGE`, `SETRANGE`, `MGET`, `MSET`, `HGETEX`, `HINCRBY`, `HRANDFIELD`, and all 49 entries from `Bitmaps`/`PackedBitfields`/`Lcs`/`HyperLogLog`/`SortedSets`/`Arrays`/`Stream`/`Keyspace`. | Additionally excludes `DISCARD`, `WATCH`/`UNWATCH`, dirty-queue `EXECABORT`, expiry, and cross-client real-time order. |

---

## 6. Per-batch sequential queue status (286 queued visible `standalone-core` entries)

Reproduced from `reconcile_sequential.py --ref HEAD` and `check_sequential.py --counts`:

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

## 7. C1 residual gaps grouped into high-leverage bounded deliverables

### Recommended next parent task (first one-PR seam)

**Deliverable A1 — Generic Clean Transaction Compositional Bridge + 19 Already-Parsed `StringArgv` Forms**
- **Scope (single bounded PR):**
  1. Parameterize the clean transaction FIFO / outer-history bridge in `Data.TypedExec` (#6154) and `WireExec` (#6226) over a general request/handler sum while **preserving the existing `Data.TypedExec` and `WireExec` public APIs** as backward-compatible specializations.
  2. Instantiate that bridge with the **19 already-parsed `StringArgv` forms** (already routed in `WireHistory.Strings`, #6257) so clean framed `MULTI`/`EXEC` covers the same 61-entry framed data surface as unbatched `WireHistory.Strings` — with **zero new argv decoders** and **zero VM changes**.
- **Dependencies:** `WireHistory.Strings` (#6257) and `WireExec` (#6226) are already landed on `main`; requires no new store types, clocks, globs, or upstream probes.
- **Why this is the highest-leverage first PR:** It resolves the exact #6226/#6257 bifurcation in one small, reviewable PR without bundling unrelated decoder or VM work, and gives every subsequent family a clean plug-in path into `TypedExec`/`WireExec`.

### Separate follow-ups & candidate scope comparison by dependencies

| Candidate scope | Exact remaining surface | Key technical dependencies | Leverage / notes |
| --- | --- | --- | --- |
| **Deliverable A1 (Recommended first PR)** — Generic clean `EXEC` bridge + 19 `StringArgv` forms | Parameterize `Data.TypedExec` / `WireExec` (preserving original APIs) and admit the 19 already-parsed `StringArgv` forms into clean framed `EXEC` | **None beyond #6226 / #6257** (0 new decoders, 0 VM changes, 0 new store/clock/glob primitives) | Tightest one-PR architectural seam; closes the #6226/#6257 split cleanly. |
| **Deliverable A2 (Follow-up per-family argv decoders)** | 12 missing core `Data`/`Hash` argv decoders (`GET`, plain `SET`, `DEL`, `APPEND`, `STRLEN`, `GETRANGE`, `SETRANGE`, `MGET`, `MSET`, `HGETEX`, `HINCRBY`, `HRANDFIELD`), then independent per-family decoders for `Keyspace` (7), `SortedSets` (9), `Arrays` (9), `Stream` (5), `Bitmaps` (5) | Deliverable A1 (for unified `WireHistory`/`WireExec` routing); existing `Wire.readFrame` and per-family `Data.*` handlers | Split into one PR per family; keeps each decoder + differential check reviewable. |
| **Deliverable A3 (Follow-up `Trace.Typed` VM expansion)** | Extend `Trace.Typed.run` (#6244) beyond its current 2 decoded commands (`HGETALL`, counted `SPOP`) to deterministic + relational handlers on `Data.Store` | Deliverable A1 (if expanding over the unified request sum); existing `Trace.Typed` witness framework | Separate bounded PR focused on executable VM coverage and `TypedDemo.lean`. |
| **Sorted-set ranges** (`zset-local` subset) | Close `zrange` partial (`BYLEX`, `LIMIT`) + 10 range/range-del entries (`zrangebyscore`, `zrangebylex`, `zrevrange*`, `zrangestore`, `zlexcount`, `zremrangeby*`) | **None beyond existing `Data.SortedSets.SortedSet`** (0 new store/clock/glob primitives) | Cleanest pure-data bounded slice; lifts `zset-local` from 9/33 to 19/33 (with `zrange` full) without new state machinery. |
| **HLL `PFCOUNT` / `PFMERGE`** (`hll` 1/3 → 3/3) | 2 entries (`pfcount`, `pfmerge`) on existing `.string` HLL registers | Dense/sparse 16,384-register merge + cardinality estimation; explicit handling of `PFCOUNT`'s cached-header write side-effect (`pfcount-cache` probe clears bit 120 despite `readonly` flag) | Small entry count (2), closes the `hll` batch, but requires modeling the `PFCOUNT` cache-mutation subtlety. |
| **`HSCAN` (`MATCH`/`COUNT`/`NOVALUES`)** (`scan` 0/4) | `hscan` (per-key hash cursor); `sscan`/`zscan` similar; `scan` needs finite DB0 | Relational cursor/iteration invariants, binary glob (`MATCH`; can reuse/generalize `PubSub.Pattern.Glob`), optional `NOVALUES` reply shape | `HSCAN` works on existing `HashValue` without finite DB0; full `SCAN` waits on finite DB0. |
| **`DBSIZE` / `KEYS` / `RANDOMKEY`** (+ `FLUSHDB`/`FLUSHALL`) | Closes remaining 5 entries of `keyspace-local` (8/13 → 13/13). `UNLINK` and `TOUCH` are already landed (`full`) in [data-bindings-keyspace.toml](data-bindings-keyspace.toml) (#6042), excluding only lazy-free reclamation timing and access-time/`CLIENT NO-TOUCH` side effects. | **Finite DB0 representation** (current `Data.Store := Key → Option Value` has no finite key domain), binary glob (`KEYS`), admissible random choice (`RANDOMKEY`) | Medium-high dependency cost because changing or refining `Data.Store` to carry a finite key domain touches all 14 sequential shards. |
| **Stream generated IDs & trim** (`stream-data` 5/14) | `xadd` auto-IDs (`*`, `ms-*`, `MAXLEN`/`MINID`, `IDMP`), `xtrim`, `xread` (nonblocking), `xsetid`/`xdelex`/`xinfo\|stream` | Wall-clock snapshot (`*`), `ms-*` overflow, exact vs. approximate (`~`/`LIMIT`) layout boundary for `XTRIM`, producer-dedup/metadata state | Requires clock + layout-boundary interfaces; best split into exact `XTRIM`/nonblocking `XREAD` vs. clocked `*`/IDMP. |
| **List variants** (`lists-local` vs. `lists-blocking`) | `lists-local` is already **18/18** semantically modeled and **18/18** argv-decoded (`ListArgv` already covers the lexical exclusions on its 10 `partial` records). Residual gap is **`lists-blocking`** (`blmove`, `blmpop`, `blmovem`, `brpoplpush` + unifying `blpop`/`brpop` onto `Data.Store`). | Blocking scheduler, fractional timeouts, `WRONGTYPE` across `Data.Value` | Lower urgency for sequential `lists-local` (already effectively complete with `ListArgv`); blocking unification is a dedicated scheduler slice. |
| **Residual expiry-free forms in near-complete batches** | `hincrbyfloat` (`hash-local`); `incrbyfloat`, `delex`, `digest`, `set` `IFDEQ`/`IFDNE`, `msetex` (`shared-strings`); `BITRANGEINTARRAY key start end [BIT\|BYTE] [LIMIT count] [ZEROS]` (tracked in `[[gaps]]` of [data-bindings-packed-bitfields.toml](data-bindings-packed-bitfields.toml) and [data-bindings-bitmaps.toml](data-bindings-bitmaps.toml), needing signed inclusive range normalization and `BYTE LIMIT` byte-boundary completion) | XXH3 digest spec (`DIGEST`/`IFDEQ`/`IFDNE`); `long double` / binary64 formatting (`*INCRBYFLOAT`); signed range/pagination laws (`BITRANGEINTARRAY`) | Exact residual forms; avoid blanket tickets since `UNLINK`/`TOUCH` (#6042), `BITFIELD`/`BITFIELD_RO`, and dense bitmaps (#6038) are already landed. |

### Large residual gaps requiring dedicated additional budget

1. **Unified Clock, Key/Field/Member Expiry, and Eviction on `Data.Store`:** Bridging legacy `Lifetime.Expiry`/`TimedSession`/`TimedWatch`, `Data.Hash.Deadlines`/`CountedDeadlines`, and unmodeled set-member expiry (`set-expiry`, 9 entries) + `TIME` + active/passive sweep onto `Data.Store` (including `SET`/`GETEX`/`MSETEX`/`HSETEX`/`HGETEX`/`SMOVE` TTL interactions and `maxmemory` eviction).
2. **Protocol, RESP3, Response Encoding, and `Servers.Tcp` Transport:** RESP3 request/response types and encoders, `*0`/`*-1`, command-table dispatch & ACL/protected-mode/OOM guards, embedded-NUL option quirks, and TCP stream/pipelining integration.
3. **Stateful/Blocking & Multi-Key Server Subsystems:** `stream-groups` (16 entries: consumer groups, PEL, `XREADGROUP`, `XACK`, `XAUTOCLAIM`), `zset-blocking` (4) + `lists-blocking` (6) unified on `Data.Store`, `geo` (10), `scan` (4), `sort` (2), `serialization` (`DUMP`/`RESTORE`/`MIGRATE`, 3), `hash-import` (5), `connection`/`metadata`/`cross-db` (36), and **182** unqueued admin/ACL/module/debug entries.
4. **Distributed Systems, Scripting, and Persistence:** Multi-slot Cluster reconfiguration/failover/replicas (`READONLY`), multi-replica `WAIT`/`WAITAOF` quorums, Sentinel leader election (22 exclusive entries), general Lua VM/`EVALSHA`/Functions (`FCALL`/`FUNCTION`), and RDB/AOF file format & rewrite semantics.
5. **Bundled Modules, Vector Sets, and Upstream C Refinement:** **225** bundled-module entries (RedisBloom 52, RediSearch 125, RedisJSON 25, RedisTimeSeries 23), **13** in-tree vector-set entries, native Roaring bitmaps (`bitmap-default-roaring yes`), and C-implementation refinement proofs (currently **0 / 148**).
