# Experimental single-slot Cluster migration

This C1 slice extends [stable Cluster routing](stable-cluster.md) for Redis OSS
8.12.0. All 16,384 slots are assigned and all primaries share a healthy current
owner map. One slot may be explicitly open for legacy migration. Its current
owner is the source and a distinct primary is the importer. The view is fixed
during dispatch. Inputs are admitted, decoded `ASKING`, `GET`, plain `SET`,
`DEL`, `LPUSH` and count-free `LPOP`, with DB 0 stores and no expiry.
[Release and image pins](../reference.json) · [Coverage shard and upstream
digests](slot-migration.toml) · [Legacy SETSLOT setup][setslot]

For keyed requests, the first applicable row determines the route. Presence
means a key exists in the addressed primary's store, regardless of value type.
`ASK` and `MOVED` carry the agreed slot and destination primary identity. A
local route runs the standalone core handler.
[Mixed-slot check][cross-slot] · [Presence and distinct keys][presence] ·
[Source and importer branches][migration] · [MOVED fallback][moved] ·
[Redis reply formatting][replies] ·
[Lean definitions](../../../../Silmaril/Servers/Redis/Cluster/Migration/Defs.lean)

| Condition | Observation |
| --- | --- |
| Keys span multiple slots. | `CROSSSLOT` at every primary, even when the slots share an owner. |
| The addressed primary is the open slot's source and has every key. | Local execution. |
| The addressed primary is the open slot's source and has some keys but is missing others. | `TRYAGAIN`. |
| The addressed primary is the open slot's source and has none of the keys. | `ASK` to the importer. |
| The addressed primary is the armed importer for the open slot, the command names distinct keys, and at least one is missing. | `TRYAGAIN`, including when all are missing. |
| The addressed primary is the armed importer for the open slot and either every key is present or all key arguments name the same key. | Local execution, including for a missing single key or a repeated missing key. |
| The addressed primary owns the agreed slot. | Local execution. |
| Any remaining route. | `MOVED` to the current owner, including an unarmed request addressed to the importer. |

`ASKING` returns `OK` and sets a bit on the issuing connection, identified by
its primary and connection identity. Fresh connections start clear. Repeating
`ASKING` keeps the bit set once. The next completed core request on that
connection clears it, whether the request executes, gets a core error, or is
rejected by routing. This includes requests for other slots. A prior `ASK`
reply is unnecessary. Other connections' bits are preserved.
[ASKING command][asking] · [Routing rejection completion][dispatch] ·
[Command completion and reset][processed] · [Clearing the flag][reset]

`dispatch_rejected_preserves_stores` frames the full map of primary stores on
every routing rejection. `dispatch_core_consumes` and
`dispatch_other_connection` establish the flag updates. For a command with an
agreed slot, `dispatch_nonowner_executes_iff` characterizes execution away
from its owner by the matching importer, the issuing connection's flag, and
the importer's key-presence guard. `dispatch_no_migration` recovers the stable
reply and full store map for every core command when there is no open slot,
regardless of the input flag.
[Lean theorems](../../../../Silmaril/Servers/Redis/Cluster/Migration/Thms.lean)

The kernel-checked history observes an `ASK`, a bare `MOVED`, a successful
write on the armed importer, and a subsequent `MOVED` on that connection. It
also checks source and importer `TRYAGAIN`, preservation of the keys, and a
successful re-armed retry. A second history supplies a settled view with the
importer as owner after deletion of the source's remaining key. The new owner
then serves the key directly and the former owner sends `MOVED`.
[Lean checks](../../../../Silmaril/Servers/Redis/Cluster/Migration/Checks.lean)

The standalone probe checks the commit, command registry, and pinned source
and upstream test digests. Its three loopback primaries run from the pinned
image and reach healthy full coverage before opening slot 5061. The probe
checks redirect payloads, both `TRYAGAIN` cases, repeated versus distinct
missing keys, connection isolation, consumption after successful commands and
errors, and store observations after rejected deletes. It checks routing again
after the harness assigns the slot to the importer. The pinned upstream TCL
tests cover basic `ASKING` and source migration responses.
[Live probe](check_slot_migration.py) · [Upstream ASKING test][asking-test] ·
[Upstream slot-migration test][migration-test]

```sh
lake build --wfail +Silmaril.Servers.Redis.Cluster.Migration.Checks
make check CHECK_TARGETS='+Silmaril.Servers.Redis.Cluster.Migration.Checks +Silmaril.Servers.Redis.Cluster.Checks'
git clone --depth 1 --branch 8.12.0 https://github.com/redis/redis.git /tmp/redis-8.12.0
python3 -B docs/projects/redis-c1/experimental/check_slot_migration.py --source /tmp/redis-8.12.0 --live
```

Migration orchestration, key transfer and the handoff protocol are external to
the model. The profile covers routing in a supplied view and assumes healthy
primaries, completed in-scope commands and persistent connection identities
for the duration of the history. Networking, framing, admission policy,
transactions, scripts, trimming, stale views, replicas and failover are
outside the profile. Source inspection and probe agreement cover this slice
at the stated observation boundary. General equivalence to Redis C remains
open.

[setslot]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster_legacy.c#L6346-L6413
[cross-slot]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.c#L1358-L1370
[presence]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.c#L1389-L1435
[migration]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.c#L1476-L1502
[moved]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.c#L1526-L1529
[replies]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.c#L1539-L1561
[asking]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.c#L1775-L1786
[dispatch]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4892-L4916
[processed]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3627-L3696
[reset]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3173-L3179
[asking-test]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/cluster/base.tcl#L136-L138
[migration-test]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/cluster/slot-migration-response.tcl#L20-L40
