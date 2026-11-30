# Dense bitmap commands in mixed framed Redis replay

Phase 3 adds three binary-safe argv routes to the cumulative wire-keyspace profile. The same routes admit inline and RESP2 multibulk frames into unbatched histories and mixed clean `MULTI` / `EXEC` histories. Storage is the existing shared string value, with Redis OSS 8.12.0 `bitmap-default-roaring no`, standalone primary, implicit database 0 and no expiry. Keys can contain any bytes, including an empty key, NUL and non-ASCII bytes. ASCII case folding applies to command names and the whole optional unit token. [Evidence shard](wire-bitmaps.toml) · [Wire keyspace](wire-keyspace.md) · [Typed dense bitmap profile](../data-bindings-bitmaps.toml)

| Admitted form | Logical reply or handler error |
| --- | --- |
| `GETBIT key offset` | The selected bit, MSB-first within each byte. Missing key or past the end returns `0`. |
| `SETBIT key offset value` | The old bit, with zero-filled growth through the addressed byte when necessary. Setting zero can create or extend a string. |
| `BITCOUNT key` | The population count of the entire string. A missing key returns `0`. |
| `BITCOUNT key start end` | Population count over the inclusive range in bytes. |
| `BITCOUNT key start end BYTE` | The same inclusive byte range. |
| `BITCOUNT key start end BIT` | Population count over the inclusive range in MSB-first bits. |

Numeric tokens use the existing canonical signed LP64 grammar. This admits signed 64-bit endpoints and rejects leading zeros except for zero itself, `+1`, `-0`, embedded NUL, empty tokens and values outside the signed 64-bit interval. The typed atomic checks that a bit offset is nonnegative and addresses a byte strictly below `proto-max-bulk-len`. SETBIT then checks that the value is `0` or `1`. Those checks precede key lookup. A valid invocation on an existing non-string returns `WRONGTYPE Operation against a key holding the wrong kind of value`. Admitted domain and wrong-type errors preserve the entire store and occupy their own EXEC array positions. BITCOUNT interprets negative bounds relative to the end in the chosen unit, clips the range to the string, and counts zero for an empty range. Existing string lengths obey the source normalizer's `LONG_MAX / 8` precondition. The model assumes valid bulk limits, enough memory and no eviction or external store mutation. [Pinned handlers](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/bitops.c) · [Pinned signed parser](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c)

| Boundary | Scoped argv diagnostic | Pinned RESP2 observation |
| --- | --- | --- |
| Incorrect GETBIT or SETBIT arity, or BITCOUNT missing its key | `wrongArity` | `ERR wrong number of arguments for '<name>' command` |
| BITCOUNT single endpoint, extra operands or unknown unit | `countSyntax` | `ERR syntax error` |
| Offset lexical failure or overflow | `offsetInteger` | `ERR bit offset is not an integer or out of range`, also the typed offset domain error |
| SETBIT value lexical failure or overflow | `bitInteger` | `ERR bit is not an integer or out of range`, also the typed bit-value domain error |
| BITCOUNT endpoint lexical failure or overflow | `rangeInteger` | `ERR value is not an integer or out of range` |

The diagnostic table reports the pinned boundary probes. Compound excluded argv can reach a Redis handler check earlier than the scoped decoder, which admits only tokens in its grammar. Redis's `strcasecmp` accepts the probed multibulk unit `bIt\x00\xff`. The scoped decoder requires a whole-token match and consumes the complete rejected frame while retaining the following bytes. The pinned server queues `BITCOUNT k 0` in MULTI and returns a syntax error at that array position during EXEC. The scoped clean profile rejects that queue at admission. [Pinned BITCOUNT registry](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/bitcount.json) · [Boundary fixtures](../../../../Silmaril/Servers/Redis/WireExec/Bitmaps/Checks.lean)

- **Argv and framing.** `BitmapArgv.name_iff`, `readInteger_iff`, `readUnit_iff` and `decode_iff` characterize the selected names, tokens and admitted requests. `WireHistory.Bitmaps.decode_selected`, `decode_inherited`, `inherited_unselected` and `decode_iff` compose the grammars with `routeWith`. `decodeFrame_iff` retains the exact suffix after either result of a complete argv decode. `decodeLog_iff` relates admitted logs to their frame IDs and event positions. The delta is three name routes and six argv shapes, using the existing two frame encodings. [Argv theorems](../../../../Silmaril/Servers/Redis/BitmapArgv/Thms.lean) · [History theorems](../../../../Silmaril/Servers/Redis/WireHistory/Bitmaps/Thms.lean)
- **Unbatched replay**. `inherited_step_iff` preserves the inherited concrete relation, including hash reply orders and set sample/store pairs. `bitmap_step_iff` and `observedStep_eq` reuse the existing typed atomic via `sumAtomic`. `wireReplay_iff` and `wireOutcomes_iff` preserve exact replies, occurrence IDs and the full final store. The cumulative router moves from 76 to 79 names. [History theorems](../../../../Silmaril/Servers/Redis/WireHistory/Bitmaps/Thms.lean)
- **Clean EXEC.** `decodeClient_iff` and `complete_iff` characterize clean finite logs. `wireReplay_iff`, `wireOutcomes_iff` and `replay_exec` relate the exact outer log and full final store to typed execution and recover the original queued frame IDs, FIFO requests and concrete replies. The cumulative router moves from 78 to 81 names including the two controls. [EXEC theorems](../../../../Silmaril/Servers/Redis/WireExec/Bitmaps/Thms.lean)
- **Two clients.** `observer_before_or_after` proves that in an outer history of one EXEC and one read-only observation, the observation uses either the entire initial or entire final store. The typed FIFO connects those stores in both cases. `execBothOrders`, `fixtureObserver` and `fifoOccurrences` use APPEND, COPY, the existing ListArgv LPUSH route, and all three bitmap routes. The same 20 commands replay unbatched. The clean EXEC has 20 queued occurrences, including two identical SETBIT requests with different original IDs and replies. Its complete final store has the binary key and its copy with bytes `80 01`, an empty key backed by a zero byte, and a one-element list containing CRLF. The other client gets null or bulk `80 01`. The pinned fixture observes from a separate connection before and after dispatch and compares the full final stores of both runs. [Kernel fixtures](../../../../Silmaril/Servers/Redis/WireExec/Bitmaps/Checks.lean) · [Pinned differential](../../../../tests/servers/redis-data/check_wire_bitmaps.py)

The sequentially consistent model assumes finite completed logs and at most one clean batch per client. Native Roaring and automatic conversion, BITOP, BITPOS, packed bitfields, bitmap enumeration and internal bitmap commands, timing, expiry, WATCH, DISCARD, dirty or aborted transactions, RESP3, response encoding, transport and VM execution are outside scope. Upstream correspondence is finite differential evidence. A refinement theorem against the Redis C implementation remains open. [Pinned reference](../reference.json)

```sh
targets='+Silmaril.Servers.Redis.WireExec.Bitmaps.Checks +Silmaril.Servers.Redis.Data.Bitmaps.Checks +Silmaril.Servers.Redis.WireExec.Keyspace.Checks +Silmaril.Servers.Redis.WireExec.Foundation.Checks +Silmaril.Servers.Redis.WireHistory.Strings.Checks +Silmaril.Servers.Redis.WireExec.Strings.Checks +Silmaril.Servers.Redis.WireHistory.Checks +Silmaril.Servers.Redis.WireExec.Checks'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/WireBitmapsAxioms.lean
python3 -B tests/servers/redis-data/check_wire_bitmaps.py
```

To verify release and source agreement as well, download the two archives outside the checkout and pass their paths to the runner.

```sh
pins=$(mktemp -d)
curl -fL https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz -o "$pins/release.tar.gz"
curl -fL https://github.com/redis/redis/archive/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2.tar.gz -o "$pins/source.tar.gz"
python3 -B tests/servers/redis-data/check_wire_bitmaps.py --release-archive "$pins/release.tar.gz" --source-archive "$pins/source.tar.gz"
```
