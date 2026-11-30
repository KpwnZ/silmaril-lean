# Experimental clean framed Redis EXEC with strings

`WireExec.Strings` uses the existing mixed router for both unbatched and
queued frames. Its argv surface is the list, hash, counted-hash and set forms
from clean EXEC and the 19 expiry-free string forms from the mixed unbatched
router. The original clean EXEC entry points use their existing router.
[Clean EXEC (#6226)](wire-exec.md) · [Mixed router (#6257)](wire-string-histories.md) ·
[Exact string forms](string-argv-coverage.toml) · [Composition recommendation (#6294)](https://github.com/hiloopai/silmaril-lean/pull/6294)

Each client supplies one finite byte log and a layout with one slot per frame.
The layout admits unbatched commands alone or one argument-free MULTI and EXEC
with a FIFO, optionally surrounded by unbatched commands. Parsing consumes
the entire log. The original clean-log checks apply to every frame, including
administrative replies, unique IDs and event positions, client order and EXEC
reply length. The decoder retains each queued invocation and pairs its original
frame ID with its EXEC-local operation. The scheduler sees one outer invocation
at EXEC's frame and a singleton for each unbatched frame. EXEC runs the FIFO
at the store at that outer position. The scheduling model is sequential
consistency with per-client program order. [Definitions](../../../../Silmaril/Servers/Redis/WireExec/Strings/Defs.lean)

- `decodeClient_iff` and `complete_iff` characterize exact mixed framing and
  completion. `prefix_slots` recovers the original IDs and both event
  positions.
- `wireReplay_iff` and `wireOutcomes_iff` give both directions at a fixed
  choice list and across all lists. The identified outer log, concrete
  responses and full final store occur on both sides. The same mixed handler
  relation handles singleton calls and the EXEC FIFO, including concrete
  HGETALL orders and SPOP samples with their correlated stores.
- `replay_exec` recovers a contiguous FIFO execution with the exact queued
  frame IDs, typed requests and ordered concrete replies. Its prefix and suffix
  meet the batch at the batch's input and output stores.

[Theorem header](../../../../Silmaril/Servers/Redis/WireExec/Strings/Thms.lean)

The checked two-client fixture queues binary SET NX, LLEN of the string key,
list and hash writes, HGETALL, counted HGETDEL, SADD, counted SPOP, and GETSET.
The WRONGTYPE occupies its original EXEC slot. GETSET returns the binary value
written before the error and installs the final value. A second client using
GETEX sees null before EXEC or the final value after EXEC. For either checked
hash order and either checked SPOP sample, every replay rules out the partial
binary value as that client's reply, for any final store.
[Kernel checks](../../../../Silmaril/Servers/Redis/WireExec/Strings/Checks.lean)

The Redis 8.12.0 probe reads those exact frames and expected outcomes from Lean.
It runs the reader before EXEC and after EXEC in separate runs and compares
all frame replies, all four final key values and the database size. It checks
the concrete sampled member against the final set and preserves the observed
order within reply arrays. [Evidence shard](wire-string-exec.toml) ·
[Pinned source and runtime](../reference.json) ·
[Redis MULTI/EXEC source](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c)

The profile excludes dirty queues, WATCH, DISCARD, expiry, timing, ACLs,
blocking, Cluster, network delivery, reply encoding and VM execution. The
Redis comparisons are empirical. Upstream C refinement is unproved.

```sh
lake build --wfail +Silmaril.Servers.Redis.WireExec.Strings.Checks +Silmaril.Servers.Redis.WireExec.Checks +Silmaril.Servers.Redis.WireHistory.Strings.Checks +Silmaril.Servers.Redis.Data.TypedExec.Checks
make check CHECK_TARGETS='+Silmaril.Servers.Redis.WireExec.Strings.Checks +Silmaril.Servers.Redis.WireExec.Checks +Silmaril.Servers.Redis.WireHistory.Strings.Checks +Silmaril.Servers.Redis.Data.TypedExec.Checks +Silmaril.Servers.Redis.Trace.Thms'
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/WireStringExecAxioms.lean
python3 -B tests/servers/redis-data/check_wire_string_exec.py
```
