# Redis C1 string argv

`StringArgv` admits the 19 typed string forms in the Redis OSS 8.12.0
string bindings. It is a standalone family for an authenticated ordinary client
on a standalone LP64 primary with one logical database and no expiry. `Wire`
supplies strict RESP multibulk and bounded inline framing at a fresh request
boundary. The multibulk grammar requires literal CRLF and positive array
counts. Redis also handles nonpositive counts and skips delimiter bytes in
places where this reader validates them. Transport limits, socket behavior,
ACLs, replication, transactions and Cluster are outside the profile.
[Wire profile](../../../../Silmaril/Servers/Redis/Wire/Defs.lean) ·
[String bindings](../data-bindings-strings.toml) ·
[Evidence shard](string-argv-coverage.toml) · [Source and runtime pin](../reference.json)

| Command | Admitted arguments after the name |
| --- | --- |
| `GETDEL`, `GETEX`, `INCR`, `DECR` | `key` |
| `GETSET`, `SETNX` | `key value` |
| `MSETNX` | `key value [key value ...]` |
| `SUBSTR` | `key start stop` |
| `INCRBY`, `DECRBY` | `key delta` |
| `SET` | `key value`, followed by `GET`, one of `NX`, `XX`, `IFEQ expected`, `IFNE expected`, or a condition and `GET` in either order |

Command and modifier keywords use whole-token ASCII case folding. Keys,
values, comparison operands and numeric words keep their original octets.
A comparison consumes the next argument even if it spells `GET`. The scoped
`SET` grammar requires at least one modifier. The foundation covers plain
`SET` and `GETRANGE`. [Pinned command registry](https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands) ·
[Pinned SET registry](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/set.json) ·
[Pinned SUBSTR alias](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/substr.json)

## Rejection and execution

An incomplete or invalid frame retains the full buffer and store. A complete
frame consumes its prefix and returns the exact suffix, including on argv
rejection or a typed handler error. Argv diagnostics distinguish empty argv,
a command outside the family, wrong arity, plain `SET`, and rejected `SET`
or `GETEX` option tails. Empty inline argv yields `missingCommand` in this
pure API. Redis skips the line and emits no reply. Redis checks registered
arity before dispatch, while `MSETNX` detects a dangling key inside its handler
and emits the same wrong-arity reply. `setOptions` and `getexOptions` are
profile diagnostics. They cover both malformed option lists and upstream forms
outside the profile. [Definitions](../../../../Silmaril/Servers/Redis/StringArgv/Defs.lean) ·
[Pinned arity check](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4667-L4678) ·
[Pinned MSETNX handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L757-L820)

Malformed numeric words of the right arity reach `Data.Strings.step` and
produce handler errors. `SUBSTR` validates start, then stop, before key
lookup. It uses inclusive byte offsets, rejects reversed negative ranges with
an empty bulk, and clips a sufficiently negative end to zero on a nonempty
string. `INCRBY` and `DECRBY` validate the operand before lookup. `DECRBY`
returns `ERR decrement would overflow` on the minimum signed operand before
checking the key type or stored bytes. With a valid operand, the arithmetic
handler checks the key type, parses stored bytes, then checks the sum. Numeric
conversion failure gives `ERR value is not an integer or out of range`, and a
sum outside signed 64-bit gives `ERR increment or decrement would overflow`.
The canonical decimal grammar excludes plus signs, redundant leading zeroes,
negative zero, whitespace, non-ASCII bytes and embedded NULs.
[Pinned decimal conversion](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L487-L551) ·
[Pinned range handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L651-L690) ·
[Pinned arithmetic handlers](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L914-L979)

`MSETNX` preserves all pairs in argv order. Any existing key, including one
with a non-string type, blocks every write. With all keys absent, writes occur
in input order and the last value for a repeated key wins. The pinned probe
also observes last-write order with the separate counted `MSETEX` form and its
`ERR wrong number of key-value pairs` diagnostic for a short argument list.
[Pinned multi-key handlers](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L757-L887)

## Upstream boundaries

- Redis treats repeated `GET`, `NX`, and `XX` as idempotent and takes the last
  operand for repeated `IFEQ` or repeated `IFNE`. Mixed conditions give
  `ERR syntax error`, as do missing comparison operands and unknown options.
  Redis recognizes NUL-terminated option prefixes such as `GET\0suffix` and
  `IFEQ\0suffix`. The Lean profile rejects repeated modifiers, mixed conditions,
  missing operands, and nonmatching whole tokens. [Pinned option parser](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L302-L430)
- `SET ... GET` fetches the old value before testing a write condition, so a
  non-string yields `WRONGTYPE` even when `NX` would block the write. Without
  `GET`, `NX` and `XX` test existence across types, and `IFEQ` and `IFNE`
  compare exact bytes on existing strings. `IFEQ` fails on a missing key and
  `IFNE` can create one. The excluded digest conditions use XXH3 and validate
  digest length only on the relevant existing-string path. The probe sees
  the length error for an existing string and a write for `IFDNE bad` on a
  missing key. [Pinned SET handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L87-L153) ·
  [Pinned digest handling](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L1647-L1676)
- Redis validates `SET` expiry before `GET` and the condition. For `GETEX`,
  option syntax is checked first, then lookup and type, then the numeric
  expiry operand. A malformed expiry operand can therefore yield null for a
  missing key, `WRONGTYPE` for a list, or an integer error for a string. A
  successful `SET XX KEEPTTL` preserves the deadline. An elapsed `PXAT` can
  delete the key on an allowed `SET` or after `GETEX` returns its old value.
  `GETEX PERSIST` removes the TTL. Option-free `GETEX` preserves it upstream.
  The runner checks exact `PEXPIRETIME` values in these timed probes. The
  model has no expiry metadata. [Pinned expiry conversion](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L248-L270) ·
  [Pinned SET expiry ordering](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L87-L189) ·
  [Pinned GETEX expiry ordering](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L500-L555)
- `INCRBYFLOAT` checks the key type before parsing the old value and the
  increment as long doubles. The probe observes `ERR value is not a valid float`
  for `nan`, `ERR increment would produce NaN or Infinity` for `inf`, and
  exact written bytes `0.1` for `+1e-1`, `0.12345678901234568` for
  `0.1234567890123456789`, and `0` for `-1e-30`. Redis formats finite results
  with 17 fractional digits and trims trailing zeroes and negative zero.
  `INCREX BYINT` parses its operand before lookup and defaults to
  `[current_value, 0]` on overflow, with no write. Both commands are outside
  this profile. [Pinned float handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L981-L1012) ·
  [Pinned float conversion](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L629-L654) ·
  [Pinned formatting](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L916-L937) ·
  [Pinned INCREX handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L1209-L1309)

## Verification

The Lean theorems prove decoder agreement with the argv grammar in both
directions, execution equivalent to an exact `Wire.Frame` split and
`Data.Strings.step` result, and the store and buffer guarantees on rejection
and handler error. The Redis comparison is empirical. Each case seeds the
same logical database, pipelines one frame with `PING`, and observes exact
RESP2 reply kinds and payloads, logical key types and bytes, and total key
count. Intentional boundary differences have explicit Redis replies and state
expectations. [Theorems](../../../../Silmaril/Servers/Redis/StringArgv/Thms.lean) ·
[Kernel examples](../../../../Silmaril/Servers/Redis/StringArgv/Checks.lean) ·
[Probe runner](../../../../tests/servers/redis-data/check_string_argv.py)

```sh
targets='+Silmaril.Servers.Redis.StringArgv.Checks +Silmaril.Servers.Redis.Data.Strings.Checks +Silmaril.Servers.Redis.Wire.Checks +Silmaril.Servers.Redis.Resp.Thms +Silmaril.Servers.Redis.Trace.Thms'
lake build --wfail $targets
scripts/check-layout.sh
make check CHECK_TARGETS="$targets"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/StringArgvAxioms.lean
python3 -B tests/servers/redis-data/check_string_argv.py
```
