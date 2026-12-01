# Redis C1 exact integer ZADD replay

Stage 3 adds `ZADD` to the cumulative inline and positive RESP2 multibulk
profiles for completed unbatched histories and clean EXEC. It uses the existing
typed sorted-set command and reply adapter. The inherited bulk limit is
[1 MiB, 16 GiB] and the HyperLogLog sparse limit is fixed per run. The cumulative
profiles cover 111 data command names and 113 clean EXEC names including the
two controls. [ZCOUNT predecessor][count] · [Score reads][scores] · [Redis pin][pin]

## Admitted arguments

- The command name and the maximal initial option prefix use whole-token ASCII
  case folding. `NX`, `XX`, `GT`, `LT` and `CH` may repeat in any order,
  setting their flags idempotently. After the prefix, arguments alternate
  score then member. At least one complete pair is required. Keys and members
  are opaque bytes. An option word in member position is a member.
- Each score word matches `0` or `-?[1-9][0-9]*`, with absolute value at most
  9007199254740992 (2^53). The decoder checks the entire pair list before
  yielding a request. It reports a registry-arity exclusion first, an empty
  or odd pair tail second, an `INCR` exclusion third, then the first excluded
  score at its zero-based pair index.
- On admitted pairs, `NX+XX` yields the first typed conflict error.
  `NX+GT`, `NX+LT` and `GT+LT` yield the second conflict error. `XX`
  can combine with `GT` or `LT`. Both conflicts precede lookup, including
  on a wrong-type key, and are replies in clean EXEC. With valid options
  and admitted scores, wrong type is a handler error. Applying a valid
  `XX` to a missing key returns zero and leaves the key absent.
- Pairs apply left to right against the current member map, including repeated
  members. `NX` skips existing members and `XX` skips absent members.
  `GT` and `LT` are strict checks on existing scores and allow insertion of
  an absent member unless `XX` is set. Equal scores leave the entry unchanged.
  The default integer reply counts insertions. `CH` also counts each
  actual score change, including multiple updates to one member.
- Excluded operands include `-0`, plus signs and leading zeroes, decimal
  points, exponents, hexadecimal forms, whitespace within a decoded word,
  NUL or non-ASCII bytes, empty scores, ZCOUNT's `(` endpoints, all
  infinity and NaN spellings, wider integers even when representable, and
  underflow/overflow. C-string option aliases such as `NX\x00suffix` are
  excluded. Malformed pair lists and scores are argv exclusions, so they
  cannot produce a modeled clean completion. Upstream syntax, malformed-score,
  and dirty-EXEC errors are independently exercised in the differential.

[Grammar and decoder][argv] · [Typed update handler][typed] · [Redis command and flags][handler]

## Pinned Redis OSS 8.12.0 paths

- `ZADD` has registry arity -4. `zaddGenericCommand` scans options with
  `strcasecmp`, checks the pair shape, checks conflicts in the order above
  and then checks the `INCR` pair count. It converts every score before
  lookup, type check, key creation or any member update. Upstream conflict
  checks can therefore return before a malformed score is examined.
  [Registry][registry] · [Handler][handler] · [Arity gate][arity]
- `getDoubleFromObjectOrReply` casts the signed `long` for INT objects on
  LP64. For RAW or EMBSTR, it calls `string2d` on the SDS length.
  `string2d` checks empty/leading-whitespace input, full consumption, errno
  and NaN. ZCOUNT instead calls its range parser with separate bounds and
  infinity rules. Framed `ZADD` uses SDS score operands through both the RAW
  inline and small EMBSTR multibulk paths. For every admitted SDS number the
  mantissa has at most 16 decimal digits, is ≤ 2^53, and has exponent zero.
  Redis's Clinger fast path casts that mantissa exactly, applies the sign
  and consumes the full word. The INT cast is exact over the same interval.
  The Lean proof unpacks the normalized fields and proves that their
  significand and exponent represent the integer, including both endpoints
  and the positive-zero encoding for `0`.
  [Object conversion][objects] · [SDS conversion][string2d] · [Fast decimal path][fast] ·
  [Inline objects][inline] · [RESP2 objects][multibulk] · [ZCOUNT range parser][range] · [Exact integer lemmas][exact]
- In listpack, the whole admitted interval fits `double2ll`'s safe bound.
  Every new score round-trips via the listpack integer entry and the readback
  cast to double. B+ tree inserts or updates the double score. The per-member
  branches use strict numeric comparisons and write only when the score
  changes. Old scores are compared as decoded binary64 values, including
  fractions, subnormals and infinities. Redis compares either zero sign
  equally. Listpack can erase an old negative zero sign while B+ tree can
  retain it on equality. Both project to the same typed score. Listpack
  promotion copies the decoded scores and member bytes. The observed store
  consists of logical key types and values, with sorted sets observed as
  member-to-score maps.
  [Listpack write][listpack-write] · [Listpack integer read][listpack-read] ·
  [Integer cast guard][double2ll] · [B+ tree update][btree] · [Update comparisons][update] ·
  [Listpack promotion][promotion]
- `INCR` is outside the profile. Even an admitted operand and an admitted old
  score can require rounding, as in `1 + 2^53`. Earlier EXEC slots and typed
  initial stores can also supply arbitrary fractional or infinite scores.
  A future increment form needs an exact precondition over the reached member
  state, operand and sum, together with the single-pair, conditional skip,
  NaN-result, and logical score/null reply behavior. The typed increment
  operation remains available. The Redis oracle checks upstream examples,
  including rounded and NaN results. Raw decimal score replies, general float
  parsing or printing, C refinement, VM, transport and broader transaction
  behavior are outside this profile. [Increment and reply][handler] · [Redis double replies][replies]

## Reproduction

The kernel witnesses exercise an update and read after earlier EXEC slots,
duplicate members, typed errors, ZCOUNT, ZMSCORE, ZREM, LCS and both correlated
SPOP outcomes. The bridge preserves the exact remaining bytes, full logical
replies and stores, occurrences, queue IDs and invocation/return slots,
FIFO order, and inherited scheduling choices. The finite Redis differential
compares the same mixed frames and both storage encodings. Each of the four
storage/framing combinations also checks sequential, pipelined and clean
EXEC replies and stores, and probes upstream behavior for out-of-profile
frames. [Unbatched bridge][history] · [Clean EXEC bridge][exec] · [Kernel witnesses][witness] ·
[Lean corpus][corpus] · [Live oracle][oracle] · [Axiom audit][axioms]

```sh
lake build --wfail Silmaril.Servers.Redis.WireExec.SortedAdd.Checks
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/WireSortedAddAxioms.lean
bash scripts/check-layout.sh
curl -fL -o /tmp/redis-8.12.0-full.tar.gz \
  https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz
curl -fL -o /tmp/redis-8.12.0-commit.tar.gz \
  https://codeload.github.com/redis/redis/tar.gz/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2
python3 -B tests/servers/redis-data/check_wire_sorted_add.py \
  --release-archive /tmp/redis-8.12.0-full.tar.gz --source-archive /tmp/redis-8.12.0-commit.tar.gz
```

[count]: wire-sorted-count.md
[scores]: wire-sorted-scores.md
[pin]: ../reference.json
[argv]: ../../../../Silmaril/Servers/Redis/SortedSetArgv/Add/Thms.lean
[typed]: ../../../../Silmaril/Servers/Redis/Data/SortedSets/Defs.lean
[exact]: ../../../../Silmaril/Servers/Redis/SortedSetArgv/IntegerScore/Thms.lean
[history]: ../../../../Silmaril/Servers/Redis/WireHistory/SortedAdd/Thms.lean
[exec]: ../../../../Silmaril/Servers/Redis/WireExec/SortedAdd/Thms.lean
[witness]: ../../../../Silmaril/Servers/Redis/WireExec/SortedAdd/Checks.lean
[corpus]: ../../../../tests/servers/redis-data/WireSortedAddDifferential.lean
[oracle]: ../../../../tests/servers/redis-data/check_wire_sorted_add.py
[axioms]: ../../../../tests/servers/redis-data/WireSortedAddAxioms.lean
[registry]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/zadd.json
[handler]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L2195-L2338
[arity]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4670-L4684
[objects]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/object.c#L1162-L1193
[string2d]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L657-L681
[fast]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/fast_float_strtod.c#L540-L654
[inline]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3268-L3332
[multibulk]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3566-L3593
[range]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L712-L749
[listpack-write]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L1275-L1298
[listpack-read]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L974-L993
[double2ll]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L683-L710
[btree]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/zset_btree.c#L3850-L3896
[update]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L1770-L1934
[promotion]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L1538-L1556
[replies]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L1128-L1160
