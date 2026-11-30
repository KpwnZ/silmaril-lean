# Experimental mixed Redis wire histories

`WireHistory.decodeFrame` reads one shared Wire frame, using either the bounded
inline reader or the RESP array-of-bulks reader. The router folds only the
command name, then calls the selected family's argument reader. The dispatch
domain is the union of the three existing name tables. The hash table includes
the admitted counted forms HGETDEL and HSETEX. Arguments retain their original
bytes, and decode errors retain the selected family's diagnostic.
[List argv](list-argv.md) · [Hash and counted hash argv](hash-argv.md) · [Set argv](set-argv.md)

`driveFrameWith` returns the unconsumed suffix of a complete frame, including
when argv is empty, the command is unsupported, or the family's argument reader
rejects it. Those rejections preserve the whole store. A framing error returns
the entire input and store. An accepted frame uses the same typed handler as
the corresponding family driver. List and set replies are exact for the chosen
step, and hash enumeration retains its reply specification. `none` denotes
an inadmissible set choice. A typed handler error is a completed operation.
[Router definitions](../../../../Silmaril/Servers/Redis/WireHistory/Defs.lean)

## Completed histories

A client log supplies a byte stream and a finite list of slots carrying
occurrence IDs and invocation and return ordinals. `complete` accepts one log
per client and requires strictly increasing invocation ordinals in each log's
byte order. Each slot must consume an admitted frame and the last slot must
leave an empty suffix. The decoder attaches the original metadata to the
typed request and caches the resulting calls for scheduling. The existing SC
scheduler checks global occurrence and event validity and preserves the order
within each client.

The observation supplies concrete typed replies indexed by occurrence ID.
`wireReplay_iff` equates replay from clean wire logs with typed replay of the
decoded completed history for every scheduler choice list. `wireOutcomes_iff`
ranges over all choice lists and equates the two outcome sets on the full
identified serial log and final store. Hash reply order and the ordered bytes
of each set sample are checked against the same typed step that supplies the
next store. [Theorems](../../../../Silmaril/Servers/Redis/WireHistory/Thms.lean) ·
[Typed admissible histories](admissible-histories.md)

## Checked fixture

Two client streams mix RESP and inline frames. One client supplies RPUSH,
HSET, HGETALL, and HGETDEL. The other supplies SADD and counted SPOP.
The checked interleaving runs SADD between RPUSH and HSET. Both HGETALL field
orders and both SPOP sample orders are admitted, independently, with the same
whole final store. The list retains `x`, the hash retains only `b=y`, and the
set is removed. HGETDEL requests the field `a` twice and returns `[x, null]`.
A duplicate SPOP result is impossible for every schedule and final store.
The checks also cover client order, tagged decoder errors, suffixes, framing
failures, and a typed WRONGTYPE reply.
[Lean checks](../../../../Silmaril/Servers/Redis/WireHistory/Checks.lean)

The Redis 8.12.0 probe uses the pinned image digest, sends the fixture in the
checked serial interleaving through two clients, and compares the concrete
RESP2 replies and ending key contents with the fixture's permitted results.
This samples one interleaving and one observed pair of reply orders per run.
[Probe](../../../../tests/servers/redis-data/check_wire_history.py) · [Runtime pin](../reference.json)

```sh
lake build --wfail +Silmaril.Servers.Redis.WireHistory.Checks
make check CHECK_TARGETS='+Silmaril.Servers.Redis.WireHistory.Checks'
python3 -B tests/servers/redis-data/check_wire_history.py
```

The profile is limited to the linked admitted argv grammars over the existing
standalone typed store. It uses completed histories with program order, and
excludes transaction, timing, Cluster and network semantics. The proof is an
agreement result for the Lean models. Redis compatibility evidence is empirical.
[Evidence shard](wire-admissible-histories.toml)
