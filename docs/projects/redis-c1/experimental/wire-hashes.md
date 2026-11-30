# Counted reads, increments and random hash fields in serial replay

Three names join the cumulative serial router after the sparse-array increment,
bringing the total to 103 unbatched names and 105 with clean `MULTI` and `EXEC`.
The profile is a standalone LP64 Redis OSS 8.12.0 database with admitted
resources, no expiry, eviction or external mutation, and logical RESP2
replies. Both inline and RESP2 multibulk request frames use the shared reader.
[Prior sparse-array profile](wire-arrays.md) ·
[Redis source and image pins](../reference.json)

| Admitted argv | Logical reply and store |
| --- | --- |
| `HGETEX key FIELDS n field [field ...]` | Array of bulk values or nulls in request order, including duplicates. The store is unchanged. |
| `HINCRBY key field increment` | Signed integer sum and an updated field containing its canonical decimal bytes, or a typed error with the original store. |
| `HRANDFIELD key` | One observed field as bulk bytes, or a null scalar on absence. |
| `HRANDFIELD key count [WITHVALUES]` | Array of observed field names, or a flat alternating field/value array with WITHVALUES. Zero or a missing key gives an empty array. |

Command names use the shared ASCII case fold. In the two new keyword
positions, `FIELDS` and `WITHVALUES` use ASCII case-insensitive matching up to
the first NUL, matching the pinned `strcasecmp` sites. Keys, fields, values and
numeric tokens retain all bytes, including empty and binary strings. Token
interpretation applies only at the specified positions. For example, FIELDS
and PERSIST can be field names within the counted block. The existing
HGETDEL and HSETEX keyword rules remain whole-token.
[Pinned HGETEX parser](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L4694) ·
[Pinned HRANDFIELD dispatch](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L6158)

## Lexical boundaries and precedence

- **HGETEX** requires a positive signed decimal count through
  `2147483647` (`INT_MAX`), equal to the number of fields in the frame.
  An absent hash yields the requested number of nulls. A non-hash key
  yields WRONGTYPE. After registry arity succeeds, Redis checks type before
  its field-block parser. In the model, only grammatical HGETEX reaches
  the typed handler, so an invalid count on a non-hash key is an argv
  rejection even though Redis returns WRONGTYPE. With a missing key
  Redis validates the count and block before forming the null array.
  [Pinned HGETEX handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L5362)
- **HINCRBY** retains the increment token so its typed handler checks
  signed 64-bit conversion before lookup, then type, then the stored
  field's signed 64-bit conversion, then sum overflow. A missing field
  starts at zero. An increment of zero can create a hash and field or
  yield a stored-value error. Both signed endpoints are valid operands.
  [Pinned HINCRBY handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L5026)
- **HRANDFIELD** retains the count token. Redis first checks signed
  conversion and the range from `-9223372036854775807` through
  `9223372036854775807`, then checks flag syntax, then restricts
  WITHVALUES to magnitudes at most `4611686018427387903`. These numeric
  checks precede lookup for the admitted shapes. WRONGTYPE takes
  precedence over the empty result for zero. Positive counts draw
  distinct fields, up to the hash size. Negative counts request that
  many draws with replacement. Each WITHVALUES pair uses the binding
  from the store at that step. All forms leave the store unchanged.
  [Pinned count handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_hash.c#L5841) ·
  [Pinned range conversion](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/object.c#L1267-L1308)

Signed conversion recognizes `0 | -?[1-9][0-9]*` in the signed 64-bit
range, over the full byte string with a 20-byte limit. Leading plus,
leading zeroes, negative zero, whitespace, NUL and overflow fail.
For HINCRBY and admitted HRANDFIELD shapes these are handler errors and
remain in the same EXEC slots. A lone WITHVALUES after the key occupies
the count position and produces a numeric error.
[Pinned integer lexer](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L487)

## Scope of the model

- The typed HGETEX command takes a nonempty field list with the count
  already validated. It cannot express a malformed count or block, a repeated
  FIELDS marker outside the block, or their key-dependent error precedence.
  The typed HRANDFIELD count command has a Boolean WITHVALUES flag. It cannot
  express an unknown flag or trailing operands, or their syntax error when
  numeric conversion and range checking succeed. These argv are rejected
  even when an earlier Redis check would produce a modeled error such as
  WRONGTYPE or invalid integer.
- HGETEX expiry options can add a deadline or delete a field immediately.
  The clock-free store cannot represent deadline changes, and the typed
  HGETEX transition simply reads. PERSIST is also outside the requested
  option-free profile. It has the same read effect on the profile's
  deadline-free stores. Other hash operations such as HINCRBYFLOAT and
  HSCAN are outside this increment.
- Registry arity failures and dirty EXEC are outside clean completion.
  Some excluded forms still queue in Redis and produce an error inside
  the EXEC reply. The logical replies abstract over protocol serialization.
  In particular, RESP3 nests the HRANDFIELD WITHVALUES pairs, while the
  existing typed reply specification uses the flat RESP2 shape.
- The typed sampling relation preserves concrete field order, count,
  distinctness when required, and field/value correlation at each
  position. It abstracts over encoding-specific iteration order, shared
  PRNG state, cross-call distributions and random seed behavior. The
  admission change uses that relation directly for each observed whole
  reply.

## Proofs and verification

The existing hash arm injects each request into the same cumulative
sum type. `HashArgv.decode_iff` characterizes the new productions.
`WireHistory.Arrays.hash_step_iff` relates each cumulative observation
to `Data.Hash.atomic`, preserving the concrete reply and full next state.
`counted_hash_step_iff` identifies the exact counted handler result.
The cumulative unbatched replay equivalences preserve the whole identified
log and final store, and `replay_occurrences` identifies the original
frame IDs in the selected serial order. The clean EXEC equivalences lift
the same relation. `replay_exec` recovers the original queued frame ID
at each FIFO position, the complete reply at that position and the
contiguous typed execution from prefix store to suffix store.
[Argv proofs](../../../../Silmaril/Servers/Redis/HashArgv/Thms.lean) ·
[Unbatched proofs](../../../../Silmaril/Servers/Redis/WireHistory/Arrays/Thms.lean) ·
[Clean EXEC proofs](../../../../Silmaril/Servers/Redis/WireExec/Arrays/Thms.lean)

```sh
lake build --wfail +Silmaril.Servers.Redis.HashArgv.Checks \
  +Silmaril.Servers.Redis.WireHistory.Checks +Silmaril.Servers.Redis.WireExec.Arrays.Thms \
  +Silmaril.Servers.Redis.WireExec.Streams.Checks +Silmaril.Servers.Redis.Data.Hash.Checks \
  +Silmaril.Servers.Redis.Data.Hash.Counted.Checks
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/WireHashesAxioms.lean
python3 -B tests/servers/redis-data/check_wire_hashes.py
bash scripts/check-layout.sh
```

The pinned runtime differential checks 72 sequential replies and full
fixture-store snapshots after every command, the same 72 pipeline
replies and final store, and a 72-slot clean EXEC with queue acknowledgments,
an empty store visible from another connection before EXEC, and the full
final store. It checks four configurations covering both frame encodings
and both listpack and hashtable hashes. Each configuration also checks 22
excluded argv and four queue/error-precedence probes. Cross-family examples
include sparse arrays, strings, lists and sets. Actual random replies are
checked against their relational specification in the original wire order.
These comparisons are finite runtime evidence. The Lean proofs establish
framed/typed model agreement.
[Executable fixture](../../../../tests/servers/redis-data/WireHashesDifferential.lean) ·
[Live harness](../../../../tests/servers/redis-data/check_wire_hashes.py) ·
[Axiom audit](../../../../tests/servers/redis-data/WireHashesAxioms.lean)

The full release archive matched the pinned SHA-256 in the reference and
the three cited files matched the source commit byte for byte.

| Source file | SHA-256 |
| --- | --- |
| `src/t_hash.c` | `2a78fd1e7f70510f3b6f4d7f7160d6d97f2add5ef6f02d985aa62202eabb0d2e` |
| `src/object.c` | `b4e376746ce9ee20ef74022226b3a947117b7a401afa502911f5b25a2be14268` |
| `src/util.c` | `6d86a19f0311ce76e07f30ef6d683132d9aa11e74a40e68542649ed39bc365c4` |

[Full release archive](https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz)
