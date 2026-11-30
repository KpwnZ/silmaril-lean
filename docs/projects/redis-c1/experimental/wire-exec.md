# Experimental clean framed Redis EXEC

The profile uses one finite byte log per client of a standalone primary with a
single logical store. A client can submit admitted unbatched frames alone, or
one batch with zero or more unbatched frames on either side. A batch is a
case-insensitive, argument-free MULTI frame, a FIFO of admitted frames, and a
case-insensitive, argument-free EXEC frame. Each frame uses the existing Wire
inline or multibulk grammar. Unbatched and queued requests use the same
list, hash, counted-hash and set argv router. [Wire histories (#6205)](https://github.com/hiloopai/silmaril-lean/pull/6205)

## Completed logs and observations

A layout supplies one slot per frame and bounds the decoder's reads. The
decoder consumes the entire log and rejects any framing or routing failure.
The separate `Clean` predicate requires distinct client log IDs, globally
unique frame occurrence IDs and invocation/return positions, invocation
before return for each frame, and increasing invocation and return positions
in frame order within each client. Pipelined calls can overlap. The recorded
replies must carry an OK for MULTI, a QUEUED for each FIFO frame, one concrete
handler reply per unbatched frame, and an EXEC array with exactly one concrete
response per queued frame. Each array element keeps its order and can itself
be an array or a handler error.
[Definitions](../../../../Silmaril/Servers/Redis/WireExec/Defs.lean)

The adapter keeps every queued invocation with its frame identity. The
scheduler sees only the unbatched calls and one call per EXEC, with each outer
invocation using the original frame's ID and event positions. EXEC takes the
store at its position in the outer order. Queue acknowledgments have no
handler effects. The FIFO is the one the decoded transaction model would
supply at clean preflight. Cross-client scheduling uses sequential
consistency with per-client program order. Event timestamps provide no
cross-client real-time constraint. [Decoded transactions (#5936)](https://github.com/hiloopai/silmaril-lean/pull/5936) ·
[Typed EXEC (#6154)](https://github.com/hiloopai/silmaril-lean/pull/6154)

| Theorems | Checked property |
| --- | --- |
| `control_read_iff`, `decodePrefix_iff`, `decodeClient_iff` | Exact control framing, admitted prefixes, and complete per-client byte grammar. |
| `prefix_slots`, `complete_iff` | Frame-order occurrence metadata and the precise projection of clean completed logs to outer calls with concrete replies. |
| `clean_preflight` | The clean transaction dispatcher hands the same FIFO to its batch runner at the current store. |
| `wireReplay_iff`, `wireOutcomes_iff` | Equality of allowed outer logs and entire final stores with typed EXEC, for each choice list and across all choice lists. |
| `occurrences_exact`, `replay_exec` | Contiguous typed expansion of an identified EXEC, with the original queued frame IDs paired in order with the EXEC-local operations, exact concrete responses, and the same whole final store. |

[Theorem header](../../../../Silmaril/Servers/Redis/WireExec/Thms.lean)

## Checked example

Client A queues RPUSH, HSET, LLEN of the hash, HGETDEL with a duplicate
field, SADD, and another RPUSH. Both list writes and the set write survive the
WRONGTYPE at slot 2 (zero-based). The HGETDEL reply remains the nested array
`[v, null]`. Client B can observe LLEN of the list as zero before EXEC or
two after it. A length of one is possible in the intermediate store and is
excluded for every replay of the two-client completed log with the expected
final store. The Lean checks also exercise occurrence IDs, unbatched frames
around the transaction, an empty FIFO, invalid control placement and arity,
trailing bytes, and incorrect reply roles and lengths.
[Lean checks](../../../../Silmaril/Servers/Redis/WireExec/Checks.lean)

The Redis probe uses the pinned 8.12.0 image and the example's mixed inline
and multibulk frames. It checks the administrative replies, the exact EXEC
array, the other client's reads on both sides, and the contents and key count
of the final database. An additional clean empty EXEC returns an empty array.
The probe checks these concrete observations. The Lean exclusion of the
intermediate length is a property of the model.
[Evidence shard](wire-exec.toml) · [Pinned source and image](../reference.json) ·
[Redis queue and EXEC implementation][multi] · [Queue admission in dispatch][dispatch]

The profile excludes WATCH, key and field TTL, dirty queue admission, blocking,
Cluster, real-network delivery, and total protocol refinement. It decodes
request frames and takes recorded replies as structured observations. The
theorems cover the finite clean completed profile only.

```sh
lake build --wfail +Silmaril.Servers.Redis.WireExec.Checks
make check CHECK_TARGETS='+Silmaril.Servers.Redis.WireExec.Checks +Silmaril.Servers.Redis.Trace.Thms'
git clone --depth 1 --branch 8.12.0 https://github.com/redis/redis.git /tmp/redis-8.12.0
python3 -B docs/projects/redis-c1/experimental/check_wire_exec.py --source /tmp/redis-8.12.0
```

[multi]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L35-L235
[dispatch]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5127-L5142
