# Redis C1 hash-field deadlines

This experimental model describes one fixed key on a standalone Redis OSS
8.12.0 primary on linux/amd64. The hash uses the ordinary listpack family
(listpack or listpackex) throughout the modeled segment. The key can also be
absent or hold a non-hash value. Key TTLs are excluded, including on the hash
key itself. An empty stored field list represents absence of the key.
[Release and image pins](../reference.json) ·
[Counted hash forms on the deadline-free store](../data-bindings-hash-counted.toml)

## Decoded forms

| Redis form | Lean selector |
| --- | --- |
| `HEXPIRE key seconds [NX \| XX \| GT \| LT] FIELDS n field …` | `expire .relative .seconds` |
| `HPEXPIRE key milliseconds [NX \| XX \| GT \| LT] FIELDS n field …` | `expire .relative .milliseconds` |
| `HEXPIREAT key unix-seconds [NX \| XX \| GT \| LT] FIELDS n field …` | `expire .absolute .seconds` |
| `HPEXPIREAT key unix-milliseconds [NX \| XX \| GT \| LT] FIELDS n field …` | `expire .absolute .milliseconds` |
| `HTTL key FIELDS n field …` | `ttl .relative .seconds` |
| `HPTTL key FIELDS n field …` | `ttl .relative .milliseconds` |
| `HEXPIRETIME key FIELDS n field …` | `ttl .absolute .seconds` |
| `HPEXPIRETIME key FIELDS n field …` | `ttl .absolute .milliseconds` |
| `HPERSIST key FIELDS n field …` | `persist` |
| `HGET key field` | `hget`, the overlap with the shared handler |

The positive decoded count equals the number of fields. The expiry setters
check the count against `INT_MAX`. The queries and HPERSIST use `LONG_MAX`,
subject to the argv size. The model admits arbitrary field and value bytes
that fit the listpack profile and assumes successful allocation and dispatch.
Each step takes one nonnegative integer snapshot `now` in Unix milliseconds,
shared by all argument positions. A caller supplies each command's snapshot.
Relative setters add `now` after scaling seconds by 1000. Absolute setters
scale without adding `now`. The absolute result must fit
`SUBEXPIRE_MAX_ABS_TIME_MSEC = (2^48 - 1) >> 2 = 70368744177663`.
Stored deadlines are positive and use the same upper bound. The model
returns an abstract range error when the requested bound is exceeded.
Non-hash values produce WRONGTYPE before that check.
[Hash command handlers](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L6330-L6947) ·
[Time bound and parsing](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L952-L984) ·
[Command snapshot](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L1444-L1460)

## Command-time observations

- **Setters** visit the fields left to right and test conditions against each
  current stored binding. Missing fields return `-2`. NX requires a persistent
  field and XX requires a deadline. GT and LT compare strictly, with a
  persistent field treated as infinite. A failed condition returns `0` with
  the original binding. An accepted deadline `≤ now` deletes the field and
  returns `2`. An accepted future deadline returns `1`. The listpack setter
  can still find a stale stored field and renew it. A duplicate observes the
  earlier position's mutation. For example, a second NX fails after the
  first sets a deadline, and a second occurrence after deletion returns `-2`.
  [Listpack setter](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L1878-L1928) ·
  [Immediate expiry predicate](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L668-L677)
- **Queries** report `-2` for missing or stale fields and `-1` for persistent
  fields. A stored deadline is stale when `deadline < now`. The relative
  millisecond result at equality is therefore `0`. Millisecond replies are
  exact and second replies round up, including the absolute seconds form.
  All four queries preserve the slot. Repeated fields return identical
  replies at the same snapshot.
  [TTL query handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L6414-L6556)
- **HPERSIST** returns `-2` for missing or stale fields, leaving stale entries
  in storage. It returns `-1` for a persistent field and `1` when it removes
  a live deadline. A duplicate after successful persistence returns `-1`.
  [HPERSIST listpackex branch](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L6830-L6884)
- **HGET** returns null for a missing field. It also returns null for an accessed
  stale field and passively deletes that field on an ordinary, unpaused
  primary. HGET leaves every unaccessed field alone. Passive deletion and
  immediate setter deletion both remove the key when they remove its last
  stored field. A hash whose stored fields are all stale can still be present
  before either cleanup path runs.
  [Passive field lookup](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L2146-L2203) ·
  [Setter key deletion](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L6670-L6679)

Active expiry is a separate server action. The subkey expiry cycle selects
registered hashes and applies a quota, using its own snapshot. For listpackex
it can collect fields with deadlines strictly earlier than that snapshot and
delete a hash that loses its last stored field. The Lean transition system has
no active sweep. Initial slots may contain stale fields awaiting collection. A composition
with background expiry would supply a separate transition that removes
stored fields between command steps.
[Active subkey cycle](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L156-L232) ·
[Listpack expiry cutoff](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L1630-L1658) ·
[Active hash cleanup and key removal](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L3973-L4049)

## Extension interface and residual scope

`step now slot command` returns an abstract RESP2 reply and the updated slot.
`atomic now` is its graph. `Slot.project` forgets deadline metadata and
retains physically stored bindings, including stale fields awaiting collection.
`Slot.install` places the projected slot at one key in a shared
`Data.Store`. Lean proves the other-key frame, stale HGET and TTL
observations, the duplicate immediate-deletion replies, and HGET agreement
with the existing shared handler when that field needs no cleanup. Agreement
includes absent and wrong-type keys and the projected final store on success.
[Definitions](../../../../Silmaril/Servers/Redis/Data/Hash/Deadlines/Defs.lean) ·
[Theorems](../../../../Silmaril/Servers/Redis/Data/Hash/Deadlines/Thms.lean)

| Residual selector or state | Boundary |
| --- | --- |
| `HEXPIRE`, `HPEXPIRE`, `HEXPIREAT`, `HPEXPIREAT` on hashtable or template hashes | The profile uses listpack/listpackex. The hashtable setter can return success early for an identical stored deadline, including one that is stale. Templates have a conversion path of their own. |
| `HGETEX` with `EX`, `PX`, `EXAT`, `PXAT` or `PERSIST`, and `HSETEX` with a deadline option | These selectors each need their own deadline-setting or persistence rules. |
| `HGETDEL`, option-free `HGETEX`, and non-deadline-setting `HSETEX` on a timed hash | The existing counted shard covers these selectors on the deadline-free shared store. Other hash commands beyond the admitted forms also remain outside this timed profile. |
| Key expiry and set-member expiry | Both have separate state and command families. |
| Raw argv, including signed input, malformed counts, repeated options and alternative option placement | The interface starts at the decoded command selector, with one condition or none and a matching nonempty field block. |
| Replicas, loading and replay, paused expiry, notifications, WATCH, propagation, active scheduling and encoding changes out of the listpack family | The model observes command replies and stored bindings with field deadlines. Field order is unobserved. |

The proofs are relative to the Lean model. Redis implementation refinement
remains open. The Redis probes sample replies and stored state on the pinned
image. They disable active expiry for the command cases and exercise it
separately. A batch with `TIME` reads the same execution snapshot for exact
relative arithmetic. The stored-deadline equality case is checked in Lean
and follows the source's strict comparison.
[Pinned hash expiry tests](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/type/hash-field-expire.tcl) ·
[Kernel checks](../../../../Silmaril/Servers/Redis/Data/Hash/Deadlines/Checks.lean) ·
[Redis probes](../../../../tests/servers/redis-data/check_hash_deadlines.py)

```sh
lake build --wfail +Silmaril.Servers.Redis.Data.Hash.Deadlines.Checks
make check CHECK_TARGETS='+Silmaril.Servers.Redis.Data.Hash.Deadlines.Checks +Silmaril.Servers.Redis.Data.Hash.Counted.Checks +Silmaril.Servers.Redis.Data.Hash.Checks +Silmaril.Servers.Redis.Data.Sequential.Checks +Silmaril.Servers.Redis.Data.Sets.Checks'
python3 -B tests/servers/redis-data/check_hash_deadlines.py
```
