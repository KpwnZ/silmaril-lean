# Sorted-set byte routes and cumulative replay

This slice extends the [dense bitmap profile](wire-bitmaps-extended.md) for Redis OSS 8.12.0 standalone primary, implicit database 0, and the inherited inline and RESP2 multibulk request frames. Keys and members are opaque bytes, including empty, NUL and non-ASCII values. Command names and `REV` use whole-token ASCII case folding. The existing typed sorted-set handlers run on the shared store. Scores come from fixture setup or the initial typed store. [Evidence shard](wire-sorted-sets.toml) · [Typed sorted-set profile](../sorted-set-bindings.toml) · [Reference pin](../reference.json)

| Admitted form | Argument count including command | Concrete reply |
| --- | --- | --- |
| `ZCARD key` | 2 | Integer cardinality, 0 for a missing key |
| `ZREM key member [member ...]` | At least 3 | Integer count of members removed, 0 for a missing key or absent members |
| `ZRANK key member` | 3 | Zero-based rank or RESP2 null bulk |
| `ZREVRANK key member` | 3 | Zero-based reverse rank or RESP2 null bulk |
| `ZRANGE key start stop` | 4 | Array of member bulks |
| `ZRANGE key start stop REV` | 5 | Array of member bulks in reverse order |

`ZREM` preserves each argument occurrence, counts a removed member once and deletes the key when its last member is removed. Scores order elements numerically, with ties broken by unsigned lexicographic member bytes. Reverse rank and `REV` reverse both parts of the order. Rank bounds are zero-based and inclusive, and Redis interprets negative indexes relative to the length. A start still below zero clamps to zero. A stop beyond the end clamps to the last index. A stop still below zero, a start beyond the end, an inverted interval or a missing key yields an empty array. All five commands on a wrong-type key yield `WRONGTYPE Operation against a key holding the wrong kind of value` on admitted argv and preserve the store. [Pinned sorted-set handlers](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c)

The rank endpoints follow Redis's LP64 `getLongFromObjectOrReply` path before lookup. The shared integer grammar accepts `0`, a nonzero ASCII digit followed by zero or more digits, or the latter with a leading minus, in the inclusive range `[-9223372036854775808, 9223372036854775807]`. It rejects whitespace, plus signs, leading zeroes, `-0`, fractions, empty or NUL-containing tokens and overflow. [Pinned integer reader](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/object.c) · [Pinned decimal parser](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c)

| Excluded argv | Scoped result | Pinned observations |
| --- | --- | --- |
| Too few required arguments or surplus `ZCARD`, `ZRANK` or `ZREVRANK` arguments | `wrongArity` | Arity errors on the checked forms. `ZRANK` and `ZREVRANK` also support an optional `WITHSCORE` in Redis. |
| Score, lex or LIMIT arguments, duplicate `REV`, unknown or NUL-suffixed options | `rangeOptions` | Redis supports `WITHSCORES`, `BYSCORE`, `BYLEX` and compatible `LIMIT`; its rank handler accepts the `LIMIT` count sentinel `-1` and the probed NUL-suffixed `REV`. It rejects the probed other rank LIMIT, duplicate REV and unknown option. |
| Malformed or overflowing endpoints on an admitted option shape | `rangeInteger` | Integer error, including on the checked wrong-type key. |
| `ZADD`, `ZSCORE`, `ZMSCORE`, `ZCOUNT` and other sorted-set names | Unsupported command | Setup uses `ZADD` and store inspection uses `ZRANGE WITHSCORES` as test instrumentation. |

The decoder checks the rank option shape before the endpoints and retains the exact suffix after rejecting a complete frame. The Lean clean-EXEC decoder rejects queues containing any excluded form. The Redis oracle separately checks the excluded `ZRANK ... WITHSCORE` queue, which Redis queues and executes with a null array for the missing key. Admitted wrong-type errors occupy the original EXEC reply slots, and the subsequent FIFO operations still run.

The five first byte routes add six argv shapes and move the cumulative counts from 81 to 86 unbatched names and from 83 to 88 clean-EXEC names including controls. The older entry points keep their types, theorems and admission boundaries. The unbatched and EXEC correspondences reuse the shared framing, scheduling, request and reply identification and FIFO expansion theorems. The inherited choice relation still couples each admissible `SPOP` reply to the corresponding store. [Admission theorems](../../../../Silmaril/Servers/Redis/SortedSetArgv/Thms.lean) · [Unbatched theorems](../../../../Silmaril/Servers/Redis/WireHistory/SortedSets/Thms.lean) · [Clean EXEC theorems](../../../../Silmaril/Servers/Redis/WireExec/SortedSets/Thms.lean)

The mixed Lean witness replays 26 data frames, including inherited BITOP, BITPOS and SPOP, with the same requests and replies unbatched and in a clean EXEC. It retains queue IDs and invocation and return slots. The repeated ZREM frames occupy zero-based FIFO slots 13 and 14, retain IDs 140 and 143, and return 1 and 0. Both observer orders are witnessed for both correlated pop outcomes, with `ZCARD` returning 5 before EXEC or 4 after it. In each tested encoding, the pinned server comparisons cover 26 unbatched replies, 28 transaction frame replies with a 26-entry EXEC array, two observer reads, one complete final store per execution mode, 28 two-frame boundary pipelines and one excluded transaction. The oracle selects the expected store using the actual pop reply. Each final snapshot checks four present and two absent keys and uses DBSIZE to detect any extra keys. [Kernel witness](../../../../Silmaril/Servers/Redis/WireExec/SortedSets/Checks.lean) · [Differential runner](../../../../tests/servers/redis-data/check_wire_sorted_sets.py)

Replay assumes finite completed logs with sequential consistency, per-client order and at most one clean batch per client, with the typed handler's representable counts, sufficient resources and no external store mutation. The empirical comparison checks logical scored maps, projecting signed zeros as in the typed model. It exercises listpack and B+ tree fixtures. Score lexical decoding and formatting, expiry, timing, WATCH, DISCARD, dirty or aborted transactions, RESP3, reply encoding, transport, streams and VM execution are outside this slice. Refinement against the Redis C implementation remains open.

```sh
targets='+Silmaril.Servers.Redis.WireExec.SortedSets.Checks +Silmaril.Servers.Redis.Data.SortedSets.Checks +Silmaril.Servers.Redis.WireExec.Bitmaps.Extended.Checks +Silmaril.Servers.Redis.WireExec.Bitmaps.Checks +Silmaril.Servers.Redis.Data.Bitmaps.Checks +Silmaril.Servers.Redis.WireExec.Keyspace.Checks +Silmaril.Servers.Redis.WireExec.Foundation.Checks +Silmaril.Servers.Redis.WireHistory.Strings.Checks +Silmaril.Servers.Redis.WireExec.Strings.Checks +Silmaril.Servers.Redis.WireHistory.Checks +Silmaril.Servers.Redis.WireExec.Checks'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/WireSortedSetsAxioms.lean
python3 -B tests/servers/redis-data/check_wire_sorted_sets.py
```

Pass `--release-archive` and `--source-archive` together to verify the release SHA-256, ten cited files and the five upstream command bindings. The [download commands](wire-bitmaps.md) place both archives outside the checkout.
