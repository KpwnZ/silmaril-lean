# BITPOS and BITOP in cumulative dense bitmap replay

The extension adds two byte routes to the [Phase 3 profile](wire-bitmaps.md). It supports Redis OSS 8.12.0 standalone primary, implicit database 0, dense strings with `bitmap-default-roaring no`, and the existing inline and RESP2 multibulk request frames. Keys are opaque bytes, including empty, NUL and non-ASCII keys. Command names, units and operators use whole-token ASCII case folding. [Evidence shard](wire-bitmaps-extended.toml) · [Typed dense bitmap profile](../data-bindings-bitmaps.toml)

| BITPOS form | Search |
| --- | --- |
| `BITPOS key bit` | Whole string |
| `BITPOS key bit start` | From a byte offset through the end |
| `BITPOS key bit start end` | Inclusive byte bounds |
| `BITPOS key bit start end BYTE` | Inclusive byte bounds |
| `BITPOS key bit start end BIT` | Inclusive MSB-first bit bounds |

BITPOS returns an absolute bit position. It uses canonical signed LP64 tokens for the bit and endpoints. A canonical bit value outside `0` and `1` produces the typed domain error `ERR The bit argument must be 1 or 0.` on admitted syntax. Negative bounds are relative to the end and normalized in the chosen unit. An open-ended search for zero can return the position after the string from virtual zero padding. An explicit end prevents that padding. A missing key returns `0` for a search for zero and `-1` for a search for one. An existing empty string or empty normalized range yields `-1`. [Pinned BITPOS handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/bitops.c#L2375)

| BITOP form | Source occurrences |
| --- | --- |
| `BITOP AND/OR/XOR/ONE dest source [source ...]` | At least one |
| `BITOP NOT dest source` | Exactly one |
| `BITOP DIFF/DIFF1/ANDOR dest first second [source ...]` | At least two |

Each slash separates alternative operator tokens. Argument positions, duplicate sources and destination aliasing are preserved. The existing typed handler reads all source values before updating the destination, returns the output byte length, and overwrites the destination with the dense result or deletes it when the result has length zero. Missing inputs and missing trailing bytes supply zeros. A wrong-type source returns the exact WRONGTYPE reply and preserves the whole store, even when the destination aliases a source. [Pinned BITOP handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/bitops.c#L1605)

| Excluded argv | Scoped diagnostic | Pinned observation |
| --- | --- | --- |
| Missing mandatory operands | `wrongArity` | Command arity error |
| BITPOS unit without an explicit end in the previous slot | `rangeInteger` | Integer error for the would-be end |
| Unknown unit or surplus BITPOS operands | `posSyntax` | Syntax error on the single-defect forms |
| Malformed, noncanonical or overflowing bit or range numerals | `bitInteger` or `rangeInteger` | Integer error on the checked forms |
| Unknown BITOP operator | `opSyntax` | Syntax error |
| Extra NOT source or too few DIFF, DIFF1 or ANDOR sources | `sourceCount` | Operator-specific error |
| NUL-suffixed unit or operator | `posSyntax` or `opSyntax` | The pinned C-string comparison accepts the probed prefixes |

The Lean decoder preserves the exact suffix after rejecting a complete frame. Compound excluded argv can encounter an earlier handler check in Redis. The pinned server queues the probed excess-source NOT and returns the source-count error at EXEC. The scoped model rejects the queue at admission. Admitted runtime errors such as WRONGTYPE or BITPOS's bit value error occupy their original reply positions in a clean EXEC.

The extension retains the existing `WireHistory.Bitmaps.Request`, `Data.Response`, typed dense handler and observed step, including inherited hash orders and set sample/store pairs. The previous `BitmapArgv`, `WireHistory.Bitmaps` and `WireExec.Bitmaps` profiles keep their admission boundaries. The extension adds 13 argv shapes counted as five BITPOS patterns plus eight BITOP operator patterns. The cumulative totals move from 79 to 81 unbatched names and from 81 to 83 clean EXEC names including MULTI and EXEC. [Argv theorems](../../../../Silmaril/Servers/Redis/BitmapArgv/Extended/Thms.lean) · [Unbatched theorems](../../../../Silmaril/Servers/Redis/WireHistory/Bitmaps/Extended/Thms.lean) · [Clean EXEC theorems](../../../../Silmaril/Servers/Redis/WireExec/Bitmaps/Extended/Thms.lean)

The Lean witness fixes the exact FIFO and complete final store in both observer orders. It also replays the same 29 data frames unbatched, preserves each frame's original ID and invocation/return positions, and pairs the original IDs with the EXEC-local occurrences. The repeated SETBIT requests occupy local positions 6 and 7 and return 0 and 1, respectively. The pinned differential checks 29 unbatched and 31 transaction frame replies, the 29 EXEC results in order, an independent connection before and after EXEC, both complete final stores, 19 rejected-form pipelines, and the excluded queue. Final snapshots check seven present and two absent keys and use DBSIZE to detect any extra keys. [Kernel witness](../../../../Silmaril/Servers/Redis/WireExec/Bitmaps/Extended/Checks.lean) · [Pinned runner](../../../../tests/servers/redis-data/check_wire_bitmaps_extended.py)

The proof assumes finite completed logs under sequential consistency with per-client order and at most one clean batch per client. The dense model assumes valid limits, existing string lengths at most `LONG_MAX / 8`, sufficient allocation resources and no external store mutation. Roaring, packed bitfields, bitmap index enumeration, internal bitmap commands, expiry, timing, WATCH, DISCARD, dirty or aborted transactions, RESP3, response encoding, transport and VM execution remain outside this profile. The Redis checks provide finite differential evidence. A refinement theorem against the Redis C implementation remains open. [Reference pin](../reference.json)

```sh
targets='+Silmaril.Servers.Redis.WireExec.Bitmaps.Extended.Checks +Silmaril.Servers.Redis.WireExec.Bitmaps.Checks +Silmaril.Servers.Redis.Data.Bitmaps.Checks +Silmaril.Servers.Redis.WireExec.Keyspace.Checks +Silmaril.Servers.Redis.WireExec.Foundation.Checks +Silmaril.Servers.Redis.WireHistory.Strings.Checks +Silmaril.Servers.Redis.WireExec.Strings.Checks +Silmaril.Servers.Redis.WireHistory.Checks +Silmaril.Servers.Redis.WireExec.Checks'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/WireBitmapsExtendedAxioms.lean
python3 -B tests/servers/redis-data/check_wire_bitmaps_extended.py
```

Pass both `--release-archive` and `--source-archive` to compare the release SHA-256 and cited upstream files. Retrieve the two archives outside the checkout using the [pinned download commands](wire-bitmaps.md).
