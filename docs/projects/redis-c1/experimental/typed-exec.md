# Experimental clean EXEC for typed Redis histories

An outer action is a typed singleton or an EXEC carrying a FIFO of typed
requests admitted to a clean transaction queue. The input boundary is dispatch,
when Redis starts the queue against the current store. The model covers a
standalone primary with one finite logical store and the existing limits and
admission assumptions of the typed foundation, nonblocking lists, hashes,
counted hashes and sets. The clean queue boundary comes from
`Transaction.Dispatch.stepWith`, which reverses its newest-first queue for
EXEC. [Decoded queue model (#5936)](https://github.com/hiloopai/silmaril-lean/pull/5936)

The EXEC reply contains one typed response per queued command. An error occupies
its original slot and leaves that slot's input store intact. Later commands
continue from there. Handler choices such as hash iteration order remain
relational, and each observation carries a concrete reply with any nested array
order intact. The outer transition publishes that entire response and the
ending store together. An empty FIFO returns an empty reply list and leaves
the store intact. [Definitions](../../../../Silmaril/Servers/Redis/Data/TypedExec/Defs.lean)

## Completed histories

The #6138 bridge applies directly to the outer action and reply types. Its
finite choices schedule whole actions in client invocation order. The outer
log carries the original occurrence IDs. Indices in `batchLog` are local to
one EXEC. The bridge uses sequential consistency, so calls on different clients
have no real-time order constraint. [Completed-history bridge (#6138)](https://github.com/hiloopai/silmaril-lean/pull/6138)

| Theorem | Checked property |
| --- | --- |
| `batchLog_exact` | At matching lengths the inner log recovers the full FIFO and concrete reply list in order. |
| `error_preserves_store` | A failed typed handler leaves the store at that slot intact, including writes by earlier slots. |
| `legal_exec_iff` | An outer schedule with a designated EXEC is legal exactly when its prefix, whole typed segment and suffix compose through the two EXEC boundary stores. |
| `replay_exec` | Every replay of a completed outer history expands a designated EXEC into its contiguous typed segment, preserving the FIFO, concrete replies and entire final store. |
| `legal_singletons_iff` | On mapped singleton logs, outer legality agrees exactly with baseline typed legality, preserving IDs, replies and final store. |

[Theorem header](../../../../Silmaril/Servers/Redis/Data/TypedExec/Thms.lean)

The Lean example queues LPUSH, HSET, LLEN of the hash, HGETALL, SADD and
another LPUSH. Both concrete HGETALL permutations lead to the same final store.
A second client's LLEN of the list sees length zero before the EXEC or two
after it. In this fixture, neither outer order can explain an observed length
one with the same final store, even though the first LPUSH alone produces that
length. The checks also cover empty EXEC and reject a reply list missing slots.
[Lean checks](../../../../Silmaril/Servers/Redis/Data/TypedExec/Checks.lean)

## Evidence and bounds

Redis 8.12.0 appends admitted requests to the queue and writes the EXEC reply
array in queue order. A command-table rejection, such as wrong arity, can
dirty the queue and produce EXECABORT before any handler runs. A wrong-type
handler error occurs during EXEC and occupies a slot. The model starts after
queue admission and successful EXEC preflight. MULTI, DISCARD, queue-time
rejections, WATCH, expiry, ACL or resource gates, database selection, and wire
encoding are outside the proof. The pinned probe checks examples at the wire
boundary. An implementation refinement theorem remains open.
[Pinned queue and EXEC implementation][multi] · [Dispatch and arity checks][dispatch] ·
[Upstream transaction tests][tests] · [Redis transactions guide][guide]

The evidence shard records the source and image pins and upstream test names.
The two-client probe exercises the mixed FIFO and checks the replies and stored
values before and after EXEC. It also checks a queue-time wrong-arity abort and
a clean empty EXEC. [Evidence shard](typed-exec.toml) · [Pinned release and image](../reference.json)

Run from the repository root with the pinned checkout and Docker available.

```sh
lake build --wfail +Silmaril.Servers.Redis.Data.TypedExec.Checks
git clone --depth 1 --branch 8.12.0 https://github.com/redis/redis.git /tmp/redis-8.12.0
python3 -B docs/projects/redis-c1/experimental/check_typed_exec.py --source /tmp/redis-8.12.0
```

[multi]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L35-L235
[dispatch]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4800-L5142
[tests]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/multi.tcl
[guide]: https://github.com/redis/docs/blob/6a3fc1a8cfd79f58a63859f1823da66946b8b74f/content/develop/using-commands/transactions.md
