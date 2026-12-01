# Stage 2 exact ZCOUNT replay

The experimental Redis OSS 8.12.0 profile adds `ZCOUNT key min max` after
[Stage 1](wire-sorted-scores.md). It applies to finite completed histories of a
modeled standalone primary in database 0, using inline or positive RESP2
multibulk framing. It inherits the configured bulk limit in [1 MiB, 16 GiB]
and the fixed per-run HyperLogLog sparse limit. The cumulative router has 124
raw argv names, 110 unbatched data names and 112 clean EXEC names including
`MULTI` and `EXEC`. The typed union still has 111 entries across 14 shards.
[Stage 1 merge](https://github.com/hiloopai/silmaril-lean/pull/6615) ·
[Staged plan](https://github.com/hiloopai/silmaril-lean/pull/6601) ·
[Runtime and source pins](../reference.json)

## Admitted bytes and logical observations

- The command uses whole-token ASCII case folding and requires exactly three
  operands. Keys are opaque bytes, including empty keys and keys containing NUL,
  CRLF or non-ASCII bytes.
- An endpoint body is `0`, a nonzero ASCII decimal integer with no leading zero
  and an optional minus, or exactly `-inf` or `+inf` in lowercase. Integer
  magnitudes through 9007199254740992 (2^53) are included. One optional leading
  `(` makes either endpoint exclusive, including infinity endpoints. Each integer
  body maps to the exact signed binary64 value by constructing its normal fields,
  with positive zero for `0`. A leading `(` changes only the exclusivity bit.
- `-0` and `(-0` are excluded spellings. Redis can accept them and compares both
  zero signs equally. Typed stores identify signed zeros, so closed zero includes
  every stored zero and open zero excludes each. The restricted parser also
  excludes leading plus on integers, leading zeroes, decimal points, decimal
  exponents, hex floats, whitespace inside an endpoint, embedded NUL, non-ASCII,
  empty bodies, repeated `(`, NaN (including payloads), wider integer values
  (including exactly representable ones), underflow and overflow spellings, and
  other infinity spellings such as `inf`, `+INF` and `+infinity`.
- The handler counts members by score, including all members tied at an included
  endpoint. A missing key gives integer zero. A wrong-type key gives `WRONGTYPE`
  even for a reversed or empty range. A reversed range or an equal range with at
  least one exclusive endpoint gives zero on sorted sets. Equal closed endpoints
  count their ties, including stored infinities. A range with no matching members
  gives zero. The full store is unchanged for every admitted `ZCOUNT`.
- Framing errors and out-of-profile argv are admission failures. Arity is checked
  before lower and upper endpoints, in that order. A complete but excluded frame
  retains its exact suffix. An excluded queued frame yields no modeled clean
  completion. Upstream arity errors happen before queueing, whereas a correctly
  sized command with malformed endpoints can queue and produce a handler error
  in an EXEC slot. Valid missing-key and wrong-type results are modeled in the
  admitted handler. Upstream arity aborts, malformed-endpoint error slots and
  dirty transactions are outside the replay model.

[Grammar and typed mapping](../../../../Silmaril/Servers/Redis/SortedSetArgv/Count/Thms.lean) ·
[Typed handler](../../../../Silmaril/Servers/Redis/Data/SortedSets/Thms.lean) ·
[Inherited framing](wire-lcs.md)

## Pinned source paths

- The `ZCOUNT` registry binds arity 4 to `zcountCommand`, which calls
  `zslParseRange` before `lookupKeyReadOrReply` and `checkType`. For string
  argv, the range parser strips one optional `(`, calls `fast_float_strtod`
  directly with the SDS length, and checks only the byte at the returned end
  pointer and `isnan`. Embedded NUL and empty-string behavior follows from that
  check. Upstream's parser also has broader numeric, infinity and fallback paths.
  [Registry][registry] · [Range parser][range] · [Handler][count] · [Fallback][fallback]
- Inline framing builds RAW string objects from SDS tokens, including bytes
  decoded from quoted hex escapes. Ordinary small multibulk arguments use
  `createStringObject`, hence EMBSTR for the supported endpoint lengths. Those
  paths pass SDS arguments to this handler. The range parser also supports
  `OBJ_ENCODING_INT` by casting the signed `long` payload directly to double
  with the exclusive flag clear. That branch is source evidence, since these
  framed probes send SDS endpoints. On LP64, every admitted integer fits in
  `long` and has an exact binary64 representation. For the SDS decimal case,
  the supported magnitudes have at most 16 digits and parse with a zero decimal
  exponent and a mantissa ≤ 2^53. The Clinger branch casts the mantissa and
  applies the sign without scaling for exponent zero. At magnitude 2^53 the
  significand is 2^52 and its scaling factor is 2^1. The two admitted infinity
  bodies take the signed special-value branch.
  [Inline strings][inline] · [Hex escapes][split] · [Multibulk strings][multibulk] ·
  [Object encodings][objects] · [Integer fast-path limit][fast-limit] ·
  [Decimal conversion][fast-int] · [Infinity conversion][fast-inf]
- `ZADD` uses `getDoubleFromObjectOrReply`. Its object conversion casts the
  INT payload or uses `string2d` for SDS, which checks consumed length exactly,
  rejects empty and leading whitespace, and handles `errno`, range failure and
  NaN. These are separate admission paths. External setup only uses the existing
  Redis sorted-set writer to seed the differential's typed initial values.
  [ZADD call site][zadd] · [Object dispatch][double-object] · [string2d][string2d]
- Listpack starts at the first in-range entry and counts until passing the upper
  bound using strict or inclusive double comparisons. The B+ tree subtracts
  insertion ranks, floors reversed differences at zero, and uses shortcuts for
  inclusive negative-infinity minima and positive-infinity maxima. Their
  respective range checks count or exclude stored infinite members as directed
  by the bound. Listpack can turn stored negative zero into integer zero while
  the B+ tree can retain its double sign. Counts only use numeric comparison.
  [Range comparisons][comparisons] · [Listpack range][listpack] · [Listpack score write][listpack-write] ·
  [B+ tree leaf capacity][tree-capacity] · [B+ tree leaf bound][tree-leaf] · [B+ tree ranks][tree]
- The dispatcher checks arity before queueing. EXEC dispatches queued handlers
  in FIFO order and separately checks transaction flags before execution.
  [Registry arity gate][arity] · [Queue gate][queue] · [EXEC][exec]

## Model proofs and finite Redis checks

The integer lemmas prove that each admitted nonzero bit pattern unpacks to the
signed normalized significand with the correct power of two, and that the
significand represents the original magnitude exactly. Admission succeeds for
every integer in the bound, including zero. The decoder proves an iff between
successful argv admission and the exact typed command. The cumulative route
injects into the existing sorted-set arm and preserves inherited dispatch and
handler relations. Frame and log iff theorems preserve the exact suffix and
identified invocations. The replay iff theorems preserve concrete logical
replies, full stores and schedule choices. EXEC expansion keeps the original
FIFO requests, concrete replies, queue IDs, invocation and return slots and
the legal store transitions around the contiguous handler segment. Kernel
witnesses combine counts, `ZREM`, `ZSCORE`, `ZMSCORE`, `LCS`, and both
correlated `SPOP` reply/residual-store outcomes.
[Unbatched proofs](../../../../Silmaril/Servers/Redis/WireHistory/SortedCount/Thms.lean) ·
[Clean EXEC proofs](../../../../Silmaril/Servers/Redis/WireExec/SortedCount/Thms.lean) ·
[Kernel witnesses](../../../../Silmaril/Servers/Redis/WireExec/SortedCount/Checks.lean) ·
[Transitive axiom audit](../../../../tests/servers/redis-data/WireSortedCountAxioms.lean)

The differential checks each of the four listpack/B+ tree and inline/RESP2
pairings. It compares 32 admitted sequential replies with full stores, a
32-frame pipeline, and the 32 clean EXEC slots with their full stores.
One key includes 100 additional zero ties, exceeding the pinned 96-entry
B+ tree leaf capacity while staying within the listpack threshold. A mixed
eight-frame differential runs in both storage encodings and checks the store
corresponding to the selected `SPOP` outcome. Upstream-only tests check 31
excluded forms with a following admitted frame, and separately observe
malformed-endpoint error slots and a dirty arity transaction in each pairing.
The fixture verifies the Linux amd64 runtime pin, the release asset SHA-256 and
the cited source files against commit `215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`.
These are finite observations. C refinement, decimal response formatting,
general float parsing, additional sorted-set grammar, timing, VM replay and
transactions beyond the modeled clean profile are outside scope.
[Lean corpus](../../../../tests/servers/redis-data/WireSortedCountDifferential.lean) ·
[Live oracle](../../../../tests/servers/redis-data/check_wire_sorted_count.py) · [Release asset][release]

```sh
lake build --wfail Silmaril.Servers.Redis.WireExec.SortedCount.Checks \
  Silmaril.Servers.Redis.WireExec.SortedScores.Checks Silmaril.Servers.Redis.WireExec.SortedSets.Checks
lake env lean -DwarningAsError=true tests/servers/redis-data/WireSortedCountAxioms.lean
bash scripts/check-layout.sh

curl -fL -o /tmp/redis-8.12.0-full.tar.gz \
  https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz
curl -fL -o /tmp/redis-8.12.0-commit.tar.gz \
  https://codeload.github.com/redis/redis/tar.gz/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2
python3 -B tests/servers/redis-data/check_wire_sorted_count.py \
  --release-archive /tmp/redis-8.12.0-full.tar.gz --source-archive /tmp/redis-8.12.0-commit.tar.gz
```

[release]: https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz
[registry]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/zcount.json
[range]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L712-L749
[count]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L4313-L4387
[comparisons]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L432-L438
[listpack]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L1077-L1127
[listpack-write]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L1275-L1292
[tree-capacity]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/zset_btree.c#L140-L150
[tree-leaf]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/zset_btree.c#L4064-L4110
[tree]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/zset_btree.c#L4273-L4307
[inline]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3268-L3332
[split]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/sds.c#L1066-L1125
[multibulk]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3570-L3593
[objects]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/object.c#L343-L354
[fast-limit]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/fast_float_strtod.c#L235-L243
[fast-int]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/fast_float_strtod.c#L550-L654
[fast-inf]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/fast_float_strtod.c#L269-L313
[fallback]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/fast_float_strtod.c#L710-L762
[zadd]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L2264-L2277
[double-object]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/object.c#L1162-L1198
[string2d]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L657-L682
[arity]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4670-L4684
[queue]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5124-L5138
[exec]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L146-L231
