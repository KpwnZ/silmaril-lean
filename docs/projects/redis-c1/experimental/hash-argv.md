# Standalone hash argv and framing

The original experimental C1 profile covered twelve basic hash command names
and the counted HGETDEL and HSETEX forms on an expiry-free standalone primary. Redis
OSS 8.12.0 is pinned by source commit and linux/amd64 image digest. The coverage
shard lists those forms. [Cumulative hash increment](wire-hashes.md) · [Reference](../reference.json) ·
[Coverage shard](hash-argv-coverage.toml)

- **Basic forms** cover HSET, HMSET, HSETNX, HGET, HMGET, HEXISTS, HDEL, HLEN,
  HSTRLEN, HGETALL, HKEYS and HVALS. HSET and HMSET require a nonempty sequence
  of pairs. HMGET and HDEL require one or more fields. The remaining basic
  forms have fixed arity. Enumeration retains the typed handler's permutation
  specification for RESP2 replies. [Command grammar files](https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands) ·
  [Basic handlers](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L4201) ·
  [Hash tests](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/type/hash.tcl#L437)
- **HGETDEL** requires FIELDS immediately after the key. The count is canonical
  decimal in `[1, LONG_MAX]` for the pinned LP64 target and must equal the
  number of field arguments. Repeated fields count separately, and the reply
  slots reflect earlier deletions in the same command. [Grammar](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/hgetdel.json) ·
  [Command reference](https://github.com/redis/docs/blob/6a3fc1a8cfd79f58a63859f1823da66946b8b74f/content/commands/hgetdel.md) ·
  [Handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L5228) ·
  [Validation tests](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/type/hash.tcl#L827)
- **HSETEX** requires one FIELDS block with a canonical decimal count in
  `[1, INT_MAX]`. The count determines where the field/value pairs end and
  options resume. At most one of FNX or FXX and at most one KEEPTTL may appear
  across both sides of the block, in either order. The source permits these
  placements beyond the prefix order shown by the command grammar file.
  A field or value can be spelled like FIELDS or an option. The condition sees
  the original hash and successful writes use the last value for each repeated
  field. [Grammar](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/hsetex.json) ·
  [Command reference](https://github.com/redis/docs/blob/6a3fc1a8cfd79f58a63859f1823da66946b8b74f/content/commands/hsetex.md) ·
  [Parser](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L4694) ·
  [Validation tests](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/type/hash-field-expire.tcl#L1199)
- **Lexical rules** reuse the shared ASCII fold and list argv's whole-token
  keyword rule and signed decimal conversion. Keys, fields and values remain
  raw byte sequences. Redis uses `strcasecmp` for the counted keywords and can
  accept a token with a NUL and extra bytes after a recognized prefix. This
  profile requires whole tokens. HGETDEL in Redis checks key type ahead of
  command-specific syntax once its minimum arity is met. The bridge validates
  argv before looking up the key, so a malformed HGETDEL on a wrong-type key
  can produce a different error. [Canonical integer conversion](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L487) ·
  [Keyword and lookup order](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L5232)

`driveFrame` uses the shared Wire reader for RESP multibulk and inline requests.
For a complete frame, it reports either an argv rejection or an operation with
the supplied identifier, typed request and handler result. Handler errors such
as WRONGTYPE are operation results. An argv rejection consumes its frame,
preserves the exact following bytes and leaves the store unchanged. Incomplete
or invalid framing retains the entire input and store. Lean proves
`decode_iff` for the independent argv grammar, and the frame theorems relate
both outcomes to the exact frame and its suffix. [Definitions](../../../../Silmaril/Servers/Redis/HashArgv/Defs.lean) ·
[Theorems](../../../../Silmaril/Servers/Redis/HashArgv/Thms.lean) ·
[List argv precedent](https://github.com/hiloopai/silmaril-lean/pull/6117)

HGETEX, numeric and sampling commands were outside the original profile.
Scans and the deadline-bearing forms from #6142 and #6166 remain outside it. The recognized HSETEX
deadline keywords return an unsupported-form rejection. The experiment focuses
on the logical expiry-free handlers and empirical listpack and hashtable
observations. Other encodings, actual expiry, full Redis refinement, sessions
and transactions, reply encoding, and socket behavior are outside the proof.
[Counted handlers](https://github.com/hiloopai/silmaril-lean/pull/6102) ·
[Field deadlines](https://github.com/hiloopai/silmaril-lean/pull/6142) ·
[Counted deadlines](https://github.com/hiloopai/silmaril-lean/pull/6166)

## Reproduction

```sh
lake build --wfail +Silmaril.Servers.Redis.HashArgv.Checks
make check CHECK_TARGETS='+Silmaril.Servers.Redis.HashArgv.Checks +Silmaril.Servers.Redis.Data.Hash.Checks +Silmaril.Servers.Redis.Data.Hash.Counted.Checks +Silmaril.Servers.Redis.ListArgv.Checks +Silmaril.Servers.Redis.Wire.Checks +Silmaril.Servers.Redis.Driver.Checks'
python3 -B tests/servers/redis-data/check_hash_argv.py
```

The differential sends RESP2 argv to the pinned binary and feeds corresponding
byte frames with a trailing suffix through the Lean driver. It compares reply
observations, including exact rejection text, and checks the logical store
after every step. Lean checks also exercise invalid and incomplete framing,
inline rejection, arbitrary suffix bytes, and full-token keyword matching.
[Differential](../../../../tests/servers/redis-data/check_hash_argv.py) ·
[Lean checks](../../../../Silmaril/Servers/Redis/HashArgv/Checks.lean)
