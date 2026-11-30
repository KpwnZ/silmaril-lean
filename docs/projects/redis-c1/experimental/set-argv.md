# Redis C1 standalone Set argv

This experimental bridge reads one request at a fresh Wire boundary in the standalone,
64-bit, expiry-free Redis OSS 8.12.0 profile. It admits all 23 landed plain-set forms
across 18 command names. Keys and members are byte strings and may be empty or contain
NUL, CR, LF or non-UTF-8 octets. The command word and option keywords use whole-token
ASCII case folding.
[Coverage shard](set-argv-coverage.toml) · [Typed Set bindings](../data-bindings-sets.toml) ·
[Pinned source and runtime](../reference.json) ·
[Command metadata](https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands)

## Argv and precedence

The bridge reuses the existing C1 signed-decimal conversion and its grammar. The
canonical LP64 spellings are `0`, `[1-9][0-9]*`, and `-[1-9][0-9]*`, bounded to the
signed 64-bit interval. A plus sign, redundant zeroes, negative zero, whitespace,
embedded NUL, non-ASCII digits and overflow fail conversion.
[List argv conversion](list-argv.md#lexical-and-structural-profile) ·
[`string2ll`](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L487-L550)

| Position | Additional constraint |
| --- | --- |
| SDIFFCARD, SINTERCARD and exact SUNIONCARD `numkeys` | Positive and at most the number of remaining arguments |
| Cardinality `LIMIT` | Nonnegative |
| SPOP count | Nonnegative |
| SRANDMEMBER count | At least `-9223372036854775807`. Negative counts sample with replacement |

Fixed and minimum arities are checked first. SPOP and SRANDMEMBER with more than one
count-shaped argument report a syntax rejection before reading a count. Cardinality
commands validate the count, take exactly the declared key prefix, then validate each
`LIMIT value` pair from left to right. Duplicate keys keep their positions. A key can
spell `LIMIT` or `APPROX` inside the key prefix. Repeated limits are accepted by the
pinned handlers, though the command descriptors list an optional single LIMIT. Every
value must be valid. The last value caps the exact count and zero leaves it uncapped.
[Arity check](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4669-L4679) ·
[SPOP](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_set.c#L2481-L2504) ·
[SRANDMEMBER](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_set.c#L2805-L2838) ·
[SINTERCARD](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_set.c#L3355-L3384) ·
[SUNIONCARD and SDIFFCARD](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_set.c#L3704-L3786)

Count and option errors are argv rejections even where the Redis C handler reports
them. The bridge distinguishes malformed or overflowing integers, valid signed values
outside a field's range, and a key count larger than the available arguments. Redis
sometimes shares error text across those cases. For example, a malformed SPOP count
and a negative SPOP count both produce `ERR value is out of range, must be positive`.
Numeric and trailer errors win over WRONGTYPE for the counted forms. With valid argv,
WRONGTYPE is a handler response. A missing SMOVE source yields zero even with a
wrong-type destination, and an existing source checks the destination type before
testing membership.
[Integer error helpers](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/object.c#L1267-L1316) ·
[SMOVE](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_set.c#L2304-L2363)

The server uses a C-string comparison for LIMIT. The pinned probe shows that
`SINTERCARD 1 nums LIMIT\0suffix 1` can return an integer, while the bridge rejects the
option. For an empty inline frame, the bridge reports missing command and consumes the
frame. Redis skips empty argv. Unknown commands outside this family, including SSCAN and
the ten expiry-related selectors in the shard, are unsupported by this bridge.
SUNIONCARD with APPROX is excluded. Redis key discovery, ACL and routing precedence,
and resource limits beyond the Wire profile are outside the comparison.
[Wire evidence](../wire-evidence.json) · [SINTERCARD option loop](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_set.c#L3369-L3384) ·
[Redis request processing](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3875-L3975)

## Frame and reply contract

- `decode_iff` identifies the typed command given by the grammar for each successful argv.
- `driveFrame_executed_iff` characterizes accepted dispatch by a grammatical Wire
  prefix, the exact suffix, and the existing `Data.Sets.atomic` response and store
  relation. It admits each modeled permutation and sample, including the corresponding
  post-pop store.
- `driveFrame_rejected_iff` consumes the rejected argv's frame and preserves its store
  and suffix. `driveFrame_blocked_iff` retains the full input and store on incomplete or
  invalid framing. `driveFrame_handler_error` preserves the store on an executed error.
- `driveFrameWith` takes a proposed choice for concrete execution. An inadmissible
  choice yields no observation. Framing failures, argv rejections and executed handler
  errors are explicit outcomes.

Reply order, sampling probabilities, representation changes, expiration and lazy
deletion, socket timing, and reply serialization are outside the Lean observation
model. In particular, the model retains RESP-agnostic collection replies and the
runner uses RESP2 arrays for set collections. Empirical comparisons sample the pinned
binary across intset, listpack and hashtable encodings. The proofs establish agreement
with the existing Lean definitions. Redis implementation refinement remains open.
[Set model](../../../../Silmaril/Servers/Redis/Data/Sets/Defs.lean) ·
[Theorems](../../../../Silmaril/Servers/Redis/SetArgv/Thms.lean) ·
[Kernel examples](../../../../Silmaril/Servers/Redis/SetArgv/Checks.lean) ·
[Redis encoding selection](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_set.c#L163-L185)

## Reproduction

The binary runner checks the actual Redis enumeration or sample against the Lean
choice checker, with the same raw request frame on each side. Each request is followed
by a PING frame. The runner checks PONG on Redis and the exact unconsumed PING bytes on
the Lean side. It compares the logical store after each request and checks Redis's
total key count. Explicit assertions cover the NUL option, APPROX, and SSCAN boundaries.
[Runner](../../../../tests/servers/redis-data/check_set_argv.py) ·
[Lean replay](../../../../tests/servers/redis-data/SetArgvDifferential.lean)

```sh
targets='+Silmaril.Servers.Redis.SetArgv.Checks +Silmaril.Servers.Redis.Data.Sets.Checks +Silmaril.Servers.Redis.ListArgv.Checks +Silmaril.Servers.Redis.Wire.Checks +Silmaril.Servers.Redis.Driver.Checks'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
scripts/check-layout.sh
python3 -B tests/servers/redis-data/check_set_argv.py
```

```sh
lake env lean --stdin -DwarningAsError=true <<'LEAN'
module
import Silmaril.Servers.Redis.SetArgv.Thms
open Silmaril.Servers.Redis.SetArgv
#print axioms decode_iff
#print axioms driveFrame_executed_iff
#print axioms driveFrame_rejected_iff
#print axioms driveFrame_blocked_iff
#print axioms driveFrame_handler_error
LEAN
```
