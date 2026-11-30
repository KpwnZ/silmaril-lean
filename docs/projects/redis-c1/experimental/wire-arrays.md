# Bounded sparse-array framing and clean EXEC

The cumulative router adds all nine `Data.Arrays` commands under bounded argv
admission. It inherits the 91 unbatched routes from `WireHistory.Streams`, for
100 unbatched names and 102 names including the clean `MULTI` and `EXEC`
controls. The nine handlers already exist in the typed model. The request
encodings remain inline and RESP2 multibulk. The profile uses one finite
standalone LP64 database, admitted framing and resources, dense bitmaps and
no expiry, eviction or external mutation. Initial sparse arrays satisfy
`Data.Arrays.Valid`. [Prior framed profile](wire-streams.md) ·
[Typed sparse-array profile](../data-bindings-arrays.toml)

## Admitted argv

Command names use the existing ASCII case fold. Keys and stored values are
opaque bytes, including empty and binary strings. The framing layer still
applies its encoding-specific limits.

| Name | Admitted form | Logical reply |
| --- | --- | --- |
| `ARSET` | `ARSET key index value [value ...]` | Number of previously unoccupied slots written contiguously |
| `ARMSET` | `ARMSET key index value [index value ...]` | Number of newly occupied slots, with the final write winning at a repeated index |
| `ARGET` | `ARGET key index` | One bulk value or null |
| `ARMGET` | `ARMGET key index [index ...]` | One slot reply per index in argument order, including repeats |
| `ARGETRANGE` | `ARGETRANGE key start stop` | Inclusive forward or reverse slot replies, capped at 1,000,000 positions |
| `ARDEL` | `ARDEL key index [index ...]` | Number of occupied slots removed, with each slot counted once |
| `ARDELRANGE` | `ARDELRANGE key start stop [start stop ...]` | Number removed across inclusive pairs, including reversed and overlapping pairs |
| `ARLEN` | `ARLEN key` | Highest occupied index plus one, or zero for a missing key |
| `ARCOUNT` | `ARCOUNT key` | Occupied slots, including empty values, or zero for a missing key |

Each numeric token is at most 21 bytes and follows the existing canonical
decimal grammar `0 | -?[1-9][0-9]*`. The parser retains the mathematical
integer so the typed handler can apply index conversion in its existing
validation order. In particular, signed negative inputs down to
`-9223372036854775808` produce an invalid-index error when that check is
reached. Inputs from `-18446744073709551615` through
`-9223372036854775809` wrap through the pinned LP64 unsigned fallback. The
largest slot is `18446744073709551614`, `18446744073709551615` is reserved,
and a contiguous write reaching the reserved slot reports extent overflow.
Larger magnitudes within the lexical bound reach the handler's invalid-index
check. `ARGET` and `ARMGET` check type before validating admitted indices.
`ARGETRANGE` checks indices, then type, then the span. Writes and deletions
validate indices before mutation. Deleting the final occupied slot removes the
key. [Pinned handlers](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_array.c) ·
[Pinned LP64 conversion](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L553-L576)

## Exclusions and observation

The parser rejects missing, extra or unpaired arguments outside the table,
nondecimal tokens, a leading plus, leading zeroes, negative zero, whitespace,
embedded NUL, and overlong tokens. Some of these spellings are accepted by
the upstream C-string fallback, including `+1`, `01`, `-0`, leading space
and a numeric prefix followed by NUL. A selected array command's rejection
retains its frame suffix and never delegates to the inherited router.
`ARSCAN`, `ARGREP`, `ARINFO`, `AROP`, `ARINSERT`, `ARNEXT`, `ARSEEK`,
`ARRING` and `ARLASTITEMS` remain outside this profile. Their traversal,
aggregation, cursor or representation data are outside the typed array model.

Successful replies preserve bulk bytes and nulls, including nested arrays and
the ordering of positions. A hole and a missing key both yield null to
`ARGET`; `ARMGET` and `ARGETRANGE` return nulls at the corresponding positions.
The logical store retains key presence and the precise occupied index/byte
pairs. An occupied empty byte string returns an empty bulk reply. Redis can
distinguish a dirty queue's `EXECABORT` from an error inside an EXEC reply.
For instance, too few arguments for `ARSET` can dirty the queue, whereas an
odd `ARMSET` tail can pass the registry check and fail in its EXEC slot.
Both forms are outside the clean profile. Admitted handler errors remain
individual slots and later queued operations still run.

The modeled response is a logical `Data.Reply`. In particular, `ARLEN` can
return the exact unsigned length through `18446744073709551615`. At lengths
above `LLONG_MAX`, Redis emits a decimal bulk string in RESP2 and a big
number in RESP3. The shared logical reply carries neither the protocol-specific
numeric tag nor the RESP3 big-number kind. The differential checks the RESP2
conversion in the context of the producing command, retaining the difference
from ordinary bulk values. The model also abstracts over raw error framing and
messages, transport, dirty EXEC, expiry and array storage layout.
[Pinned reply serialization](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L1164-L1171)

## Adapter and proofs

`Data.ResponseAdapter.atomic` lifts a handler on the shared `Data.Store`
whose response is `Except LocalError Data.Reply`. It changes only the error
via `Except.mapError`, keeping every success payload and the entire next store.
`atomic_iff` recovers the original relation on the image of an injective
error map. Sparse arrays map `wrongType` onto the inherited shared error and
retain distinct invalid-index, extent-overflow and overlong-range errors.
Existing profiles retain their response types and replay statements at the
default specialization. A later family can supply its own injective map into
a widened error type and reuse the same completion and FIFO proofs. Any new
reply kind or command-specific projection needs its own semantics and evidence.

The argv theorem characterizes successful decoding. The cumulative framing
theorems identify the consumed frame and preserve the original slot metadata.
The unbatched replay equivalences keep each whole reply, the original IDs
under the selected serial order and the entire final `Data.Store`.
The clean EXEC equivalences use the same handler relation. The EXEC expansion
recovers the original queued frame IDs in order, the whole reply at each FIFO
position and the contiguous typed execution from the prefix store to the
suffix store. These are proofs about the bounded models. The finite runtime
comparisons provide implementation evidence for their fixtures.
[Adapter](../../../../Silmaril/Servers/Redis/Data/ResponseAdapter/Thms.lean) ·
[Unbatched proofs](../../../../Silmaril/Servers/Redis/WireHistory/Arrays/Thms.lean) ·
[Clean EXEC proofs](../../../../Silmaril/Servers/Redis/WireExec/Arrays/Thms.lean)

## Verification

Run from the repository root.

```sh
lake build --wfail +Silmaril.Servers.Redis.WireExec.Arrays.Thms \
  +Silmaril.Servers.Redis.WireExec.Streams.Checks +Silmaril.Servers.Redis.Data.Arrays.Checks
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/WireArraysAxioms.lean
python3 -B tests/servers/redis-data/check_wire_arrays.py
bash scripts/check-layout.sh
```

The differential uses the Linux amd64 Redis OSS 8.12.0 container digest in
[reference.json](../reference.json). For each encoding it compares 53
unbatched replies with full database snapshots after each step, the same
53-frame pipeline, and a clean 53-slot EXEC including queue acknowledgments
and an observer's empty store before EXEC. Each final snapshot checks both
key count and typed values. The data covers binary and empty values and
keys, holes, duplicate slots, final deletion, type precedence, signed and
unsigned boundaries, cross-family list, string, bitmap, keyspace and stream
commands, and 13 excluded forms per encoding. The live cap probe checks
1,000,000 null slots and rejection of 1,000,001. The source pin is Redis
`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`. Its four cited files match the
pinned full release archive, with these SHA-256 digests.

| File | SHA-256 |
| --- | --- |
| `src/t_array.c` | `48bb76b8d1392d8ac3d305f700390958f4ed06cd09772bf9e7d7ee81a6050a94` |
| `src/sparsearray.c` | `071254ac7ae8502768a52ec0fb554ac8734dc30075643cdc058cea0177d65a91` |
| `src/util.c` | `6d86a19f0311ce76e07f30ef6d683132d9aa11e74a40e68542649ed39bc365c4` |
| `src/networking.c` | `e73f1a34accc75529526d7287d2877ed7c2f71d4d14fede6adc0261144201f9c` |

[Fixture](../../../../tests/servers/redis-data/WireArraysDifferential.lean) ·
[Live harness](../../../../tests/servers/redis-data/check_wire_arrays.py) ·
[Axiom audit](../../../../tests/servers/redis-data/WireArraysAxioms.lean) ·
[Full release archive](https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz)
