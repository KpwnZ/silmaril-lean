# Redis C1 counted hash commands with field deadlines

This experimental profile uses Redis OSS 8.12.0 on a standalone linux/amd64
primary. It combines the counted hash forms from #6102 with the clock,
stored bindings, passive lookup and deadline operations from #6142. The
[source and test hashes](counted-hash-deadlines.toml) are pinned at
`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`. The differential uses the
linux/amd64 image digest in [reference.json](../reference.json).
[#6102](https://github.com/hiloopai/silmaril-lean/pull/6102) ·
[#6142](https://github.com/hiloopai/silmaril-lean/pull/6142)

## Admitted calls

| Decoded Redis form | Lean command |
| --- | --- |
| `HGETEX key PERSIST FIELDS n field …` | `hgetex .persist` |
| `HGETEX key PXAT ms FIELDS n field …` | `hgetex (.pxat time)` |
| `HSETEX key [FNX \| FXX] KEEPTTL FIELDS n field value …` | `hsetex condition .keepTTL` |
| `HSETEX key [FNX \| FXX] PXAT ms FIELDS n field value …` | `hsetex condition (.pxat time)` |

The interface starts after argument decoding at one fixed key. The count
matches the field names or field/value pairs, including duplicate positions,
with `1 ≤ n ≤ 512`. Field and value strings have up to 64 bytes. Use
`hash-max-listpack-entries 512`, `hash-max-listpack-value 64` and
`hash-max-template-entries 0`. The caller admits only initial and intermediate
ordinary listpack or listpackex hashes with up to 512 physically stored
fields, including a transient insertion before immediate expiry. The key
can also be absent or hold a non-hash value, which gives WRONGTYPE for
these valid calls. Runtime dispatch and allocations are assumed to succeed.
[Argument parser][parser] · [Listpack configuration][config]

A command shares a single nonnegative Unix millisecond snapshot `now` in
signed 64-bit range. PXAT uses absolute Unix milliseconds in
`0 … 70368744177663` inclusive, Redis's `(2^48 - 1) >> 2` bound.
The Lean `Timestamp` type enforces this range. Zero is admitted as a
setter argument. Stored deadlines are positive and use the existing
`Deadlines.Deadline` type. The caller supplies the snapshot and size bounds.
[Timestamp parser][expire-parse] · [Timestamp bound][expire-bound]

## Command-time behavior

- **HGETEX** reads and processes each field in argument order. A stored
  deadline strictly earlier than the snapshot yields null and the passive
  lookup deletes the field. Equality still permits the read. Only a live
  field receives the option after its value is appended to the reply.
  PERSIST clears its deadline, so repeated live fields keep returning the
  value. PXAT attaches a future deadline or deletes the field when the
  argument is at or before the snapshot. A repeated field then yields null
  after the first occurrence returned its value. Removing the last stored
  field removes the key. [Read loop and key removal][get] ·
  [Passive lookup][lookup] · [Expiry update][listpack-expiry] ·
  [Inclusive cutoff][cutoff]
- **HSETEX FNX/FXX** prechecks the original command-time visible state before
  writing any values. FNX requires all requested fields to be absent and
  FXX requires all to exist. The server scans in request order, passively
  deleting stale fields that it reaches, and stops at the first mismatch.
  Reply `0` can therefore accompany physical cleanup, including removal of
  the key. A later stale field survives an earlier mismatch. Duplicate
  occurrences make the same presence decision at the same snapshot.
  [Precheck and key removal][set]
- **Successful HSETEX** writes left to right and returns `1`. With KEEPTTL
  a write keeps the binding's stored deadline and a new field is persistent.
  An unconditional write can update a stale entry's bytes while retaining
  its stale deadline. A successful FNX precheck has already collected any
  selected stale entries it visited, so those writes create persistent
  fields under KEEPTTL. With PXAT, each value write is followed by expiry.
  A future timestamp leaves the last value for a repeated field. A
  timestamp at or before the snapshot removes each written field, including
  one just inserted, and the success reply remains `1`.
  [Listpackex value write][listpack-set] · [HSETEX write loop][set]

## Proof and differential boundary

Lean proves that the full binding of every unselected field is preserved,
that installing the projection frames every other key, and that FNX/FXX
decide using the original visible bindings. On a deadline-free slot,
HGETEX PERSIST agrees with the prior option-free HGETEX, and HSETEX KEEPTTL
agrees with its counterpart for all three conditions. These equalities
cover replies and projected stores, including missing and wrong-type
keys. The duplicate immediate-expiry theorem proves that HGETEX returns
the original value once and erases the binding before the next occurrence.
Kernel checks also cover stored-deadline equality and rejection with
passive cleanup. [Definitions][defs] · [Theorems][thms] · [Checks][checks]

The differential compares Lean replies, key presence and stored field
values with the pinned runtime, using ordinary deadline queries for
persistent and live deadlines. For stored stale fields it checks physical
presence and bytes with Redis's debug access switch, then checks that the
ordinary TTL query hides the deadline. The numeric value of a stale
deadline is checked in Lean. The probe disables active expiry and uses
Redis's cached `TIME` inside one script to supply a new PXAT exactly at
the command snapshot. This witnesses duplicate HGETEX returning the
value and then null, including final key removal, and successful HSETEX
removal at equality.
[Snapshot source][snapshot] · [Pinned upstream tests][upstream] ·
[Differential runner][probe]

Relative EX/PX, EXAT, no-option forms on timed hashes and HGETDEL remain
outside this shard. The observation model excludes key TTL, active expiry,
wire and parser behavior, encoding identity and transitions out of the
listpack family, allocation, propagation, notifications, loading and
replicas. The checks establish model theorems and sampled runtime
agreement. General Redis implementation refinement remains open.

```sh
lake build --wfail +Silmaril.Servers.Redis.Data.Hash.CountedDeadlines.Checks
make check CHECK_TARGETS='+Silmaril.Servers.Redis.Data.Hash.CountedDeadlines.Checks +Silmaril.Servers.Redis.Data.Hash.Deadlines.Checks +Silmaril.Servers.Redis.Data.Hash.Counted.Checks +Silmaril.Servers.Redis.Data.Hash.Checks +Silmaril.Servers.Redis.Data.Sequential.Checks'
python3 -B tests/servers/redis-data/check_hash_counted_deadlines.py --redis-source /path/to/redis-8.12.0
```

[parser]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L4696-L4836
[config]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/redis.conf#L2289-L2319
[expire-parse]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L952-L984
[expire-bound]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.h#L3536
[get]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L5362-L5516
[lookup]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L2146-L2203
[listpack-expiry]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L1878-L1928
[cutoff]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L668-L677
[set]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L4849-L5020
[listpack-set]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L2338-L2375
[snapshot]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L259-L278
[upstream]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/type/hash-field-expire.tcl#L1035-L1472
[defs]: ../../../../Silmaril/Servers/Redis/Data/Hash/CountedDeadlines/Defs.lean
[thms]: ../../../../Silmaril/Servers/Redis/Data/Hash/CountedDeadlines/Thms.lean
[checks]: ../../../../Silmaril/Servers/Redis/Data/Hash/CountedDeadlines/Checks.lean
[probe]: ../../../../tests/servers/redis-data/check_hash_counted_deadlines.py
