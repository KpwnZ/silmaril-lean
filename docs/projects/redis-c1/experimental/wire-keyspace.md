# Keyspace commands in mixed framed Redis replay

Phase 2 adds seven argv routes for the existing keyspace handler in an expiry-free standalone primary with implicit database 0. Key operands are raw bytes, including empty strings, NUL and bytes outside ASCII. ASCII case folding applies to command names and the single optional COPY flag. The [evidence shard](wire-keyspace.toml) records the typed bindings, proof interfaces and pinned comparison. [Wire foundation](wire-foundation.md) · [Typed keyspace profile](../data-bindings-keyspace.toml)

| Form | Operand count and argv errors | Exact logical reply |
| --- | --- | --- |
| `EXISTS key [key ...]` | At least one, otherwise `wrongArity .exists` | Count of present occurrences, including duplicates |
| `TYPE key` | Exactly one, otherwise `wrongArity .type` | Simple status `none`, `string`, `list`, `hash`, `set`, `zset`, `array` or `stream` |
| `RENAME source destination` | Exactly two, otherwise `wrongArity .rename` | Missing source gives `ERR no such key`, including same-key aliases. Otherwise `OK`, overwriting a distinct destination |
| `RENAMENX source destination` | Exactly two, otherwise `wrongArity .renamenx` | Same missing-source error, then `0` for a present destination (including an alias) or `1` for a move |
| `COPY source destination [REPLACE]` | Fewer than two gives `wrongArity .copy`. After two keys, admit an empty tail or one whole token equal to ASCII-folded `REPLACE`. Every other tail gives `copyOptions` | Equal keys give `ERR source and destination objects are the same` before source lookup. Otherwise `0` for a missing source or a present destination without REPLACE, or `1` for a copy |
| `UNLINK key [key ...]` | At least one, otherwise `wrongArity .unlink` | Count of successful logical removals, once per present key |
| `TOUCH key [key ...]` | At least one, otherwise `wrongArity .touch` | Count of present occurrences, including duplicates, with the same logical store |

Wrong arity in the pinned Redis probe returns `ERR wrong number of arguments for '<name>' command`, with the lowercase name. `copyOptions` is the scoped argv diagnostic. Redis reports `ERR syntax error` for an unknown option or a bare trailing `DB`. Redis accepts the probed explicit `DB 0`, repeated `REPLACE`, and bulk `REPLACE` followed by NUL and another byte. Their follow-up GETs check the upstream writes. The grammar excludes every explicit DB and all option tails beyond a single exact REPLACE token. RENAME and COPY alias and missing-source results are handler replies, so they can appear at their original positions in a clean EXEC reply array. [Pinned handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c) · [Boundary fixtures](../../../../Silmaril/Servers/Redis/WireExec/Keyspace/Checks.lean)

- **Argv and mixed routing.** `KeyspaceArgv.decode_iff`, `wrongArity_iff` and `copyOptions_iff` specify the scoped grammar and diagnostics. `WireHistory.Keyspace.decode_selected` gives recognized names their family result. `decode_inherited` and `inherited_unselected` preserve the inherited route and its diagnostics. The cumulative unbatched router has 76 names and clean EXEC has 78 including MULTI and EXEC. [Argv theorems](../../../../Silmaril/Servers/Redis/KeyspaceArgv/Thms.lean) · [Router theorems](../../../../Silmaril/Servers/Redis/WireHistory/Keyspace/Thms.lean)
- **Framing.** The existing inline and RESP2 multibulk reader supplies one argv and its exact suffix. `decodeFrame_iff` covers either outcome of a complete argv decode, and `decodeLog_iff` pairs admitted frames with original slot IDs and event positions. Incomplete framing is a separate error. [Framed history theorems](../../../../Silmaril/Servers/Redis/WireHistory/Keyspace/Thms.lean)
- **History.** `keyspace_step_iff` pins the exact response and whole next `Data.Store` to the existing handler. `observedStep_eq` preserves the full mixed atomic relation, including inherited hash reply orders and set sample/store pairs. `wireReplay_iff` and `wireOutcomes_iff` preserve concrete replies, original operation IDs and the whole final store. [History theorems](../../../../Silmaril/Servers/Redis/WireHistory/Keyspace/Thms.lean)
- **Clean EXEC.** `decodeClient_iff` and `complete_iff` identify the admitted clean logs. `wireReplay_iff` and `wireOutcomes_iff` relate their outer logs and full final stores to typed execution. `replay_exec` specializes the generic clean bridge to recover MULTI/QUEUED/EXEC observations, original queued frame IDs, typed FIFO, concrete reply vector and connecting stores. The same mixed bytes have kernel fixtures for unbatched replay and a clean batch followed by a singleton read. [EXEC theorems](../../../../Silmaril/Servers/Redis/WireExec/Keyspace/Thms.lean) · [Kernel fixtures](../../../../Silmaril/Servers/Redis/WireExec/Keyspace/Checks.lean)

The history profile assumes finite completed logs, sequential consistency and at most one clean batch per client. Enumeration, access metadata and TOUCH side effects, reclamation, expiry, WATCH, DISCARD, dirty transactions, RESP3, response encoding, transport and VM execution are outside the profile. The pinned differential compares Redis RESP2 replies and fixture stores empirically. Upstream C refinement remains open. [Pinned reference](../reference.json)

Dense bitmap can provide a disjoint selector to `WireHistory.routeWith`, inject its typed commands into a sum with this cumulative request, and compose its existing atomic with `Data.Sequential.sumAtomic`. The same composed decoder and relation feed `WireHistory.wireReplayWith` and the generic clean `WireExec` bridge, with a name-disjointness proof and the applicable payload bounds at admission. [Router and replay](../../../../Silmaril/Servers/Redis/WireHistory/Defs.lean) · [Clean EXEC bridge](../../../../Silmaril/Servers/Redis/WireExec/Thms.lean)

```sh
targets='+Silmaril.Servers.Redis.WireExec.Keyspace.Checks +Silmaril.Servers.Redis.Data.Keyspace.Checks +Silmaril.Servers.Redis.WireExec.Foundation.Checks +Silmaril.Servers.Redis.WireHistory.Strings.Checks +Silmaril.Servers.Redis.WireExec.Strings.Checks +Silmaril.Servers.Redis.WireHistory.Checks +Silmaril.Servers.Redis.WireExec.Checks +Silmaril.Servers.Redis.Wire.Checks +Silmaril.Servers.Redis.Data.TypedExec.Checks +Silmaril.Servers.Redis.StringArgv.Checks +Silmaril.Servers.Redis.ListArgv.Checks +Silmaril.Servers.Redis.Data.Checks'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
bash scripts/check-layout.sh
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/WireKeyspaceAxioms.lean
python3 -B tests/servers/redis-data/check_wire_keyspace.py
```

To verify the release archive and the cited source files as well, download both pinned archives outside the repository and pass their paths to the differential runner.

```sh
pins=$(mktemp -d)
curl -fL https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz -o "$pins/release.tar.gz"
curl -fL https://github.com/redis/redis/archive/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2.tar.gz -o "$pins/source.tar.gz"
python3 -B tests/servers/redis-data/check_wire_keyspace.py --release-archive "$pins/release.tar.gz" --source-archive "$pins/source.tar.gz"
```
