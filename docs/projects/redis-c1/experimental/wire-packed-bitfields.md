# Packed bitfields in serial Redis C1 replay

This profile extends the cumulative sparse-array and hash router with
`BITFIELD` and `BITFIELD_RO`, for 105 unbatched command names and 107
including the clean `MULTI` and `EXEC` controls. It uses the existing
packed bitfield state transition and sparse-array response adapter.
The profile is standalone LP64 Redis OSS 8.12.0, with
`bitmap-default-roaring no`, a dense typed store, logical RESP2 replies,
admitted resources and transport, and no expiry, eviction or external mutation.
[Prior router](wire-hashes.md) · [Dense bitmap profile](wire-bitmaps.md) ·
[Typed packed model](../data-bindings-packed-bitfields.toml) · [Redis pins](../reference.json)

## Argument grammar

Both commands have registry arity `-2` (command name and key, then optional
arguments). The key may be empty or binary. The router folds ASCII case over
the whole command name. It reads inline or RESP2 multibulk frames and admits
at most 128 argument tokens after the key, including subcommand names, mode
directives and operands. Thus 32 four-token writes or 64 two-token directives
fit exactly. The same bound applies to a malformed tail. A missing key
argument or a tail longer than 128 tokens is an argv rejection. The cap is
specific to this model. The pinned server accepts the tested 129-token forms.
[BITFIELD registry](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/bitfield.json) ·
[BITFIELD_RO registry](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/bitfield_ro.json)

| Group | Arguments | Slot on successful preparation and lookup |
| --- | --- | --- |
| `GET` | encoding, offset | Current field as an integer |
| `SET` | encoding, offset, value | Previous field as an integer, or null under FAIL |
| `INCRBY` | encoding, offset, increment | Updated field as an integer, or null under FAIL |
| `OVERFLOW` | `WRAP\|SAT\|FAIL` | No slot |

The subcommand and mode positions use ASCII case-insensitive matching up to
the first NUL. Encoding starts with lowercase `i` (signed) or `u` (unsigned).
The suffix up to the first NUL must give width 1–64 for signed or 1–63
for unsigned. Offsets are absolute bit positions or `#` followed by a
field index, multiplied by the width. Offsets and mutation operands consume
the whole token, so a NUL suffix makes them invalid. The integer lexer
uses `0 | -?[1-9][0-9]*` with at most 20 bytes and signed 64-bit bounds.
A leading plus, leading zeroes, negative zero, whitespace and out-of-range
integers fail conversion. An offset must resolve to a nonnegative signed
64-bit position whose starting byte is strictly below the configured
`proto-max-bulk-len`. A field can extend across that byte boundary.
[Lexers](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/bitops.c#L734-L805) ·
[Signed conversion](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/util.c#L487-L549)

A token with an unknown subcommand, or a group missing operands, represents
a handler syntax error at that position. An unrecognized mode has its own
handler error. Within an otherwise complete GET, SET or INCRBY group, the
handler checks encoding, offset, then any mutation operand. The first
preparation error is returned before lookup or writes. Once preparation
succeeds, `BITFIELD_RO` rejects any SET or INCRBY before checking the key's
type. Both commands accept a key followed by zero groups or just valid mode
directives. They still check type and return an empty array for a missing
or string key. Non-string keys yield WRONGTYPE when preparation and
the command-form check succeed.
[Group parser](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/bitops.c#L2613-L2687) ·
[Handler order](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/bitops.c#L2905-L2991)

## Execution and replay

Bits are stored most significant first, and signed fields use two's
complement. Missing bytes read as zero. Before any operation executes, a
writable command grows the dense string to the maximum requested write
extent. A FAIL slot leaves the bits unchanged, while this initial growth
can create or extend the key even if every write fails. Mode starts at WRAP
on every command and directives change it for later mutations. WRAP
reduces to the field width, SAT clamps, and FAIL produces a null scalar slot.
For unsigned SET, negative operands are interpreted as unsigned 64-bit
values and saturate high. For signed SAT SET below width 64, the pinned
signed-intermediate comparison also saturates high when the field maximum
minus the operand is at least `2^63`.
[Overflow implementation](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/bitops.c#L613-L700) ·
[Dense execution](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/bitops.c#L2689-L2778)

The adapter lifts handler errors into the cumulative vocabulary and leaves
successful replies and the entire next store intact. One queued command
occupies one FIFO slot even if it returns a handler error, an empty array
or an array mixing integers and nulls. The server rejects a keyless command
while queuing and aborts the dirty EXEC. Such transactions are outside clean
replay. The model's 128-token cap can exclude commands that Redis queues
and executes. The profile also excludes native Roaring values, automatic
conversion, protocol error serialization, ACL and resource admission,
notifications, replication, persistence and external mutation.

`PackedBitfieldArgv.decode_iff` relates the bounded decoder to its ordered
group grammar. `WireHistory.PackedBitfields.frame_step_iff` connects a
complete frame and its suffix to the grammar and typed handler.
`packed_response_iff` identifies the entire result of the packed handler
for an arbitrary observed reply and store, and `inherited_step_iff` preserves
the previous router's observations. Unbatched replay preserves the complete
log and final store and accounts for original occurrence IDs.
`WireExec.PackedBitfields.replay_exec` identifies the original queued
frame ID, request and concrete reply in each FIFO position, and gives the
contiguous typed execution between the prefix and suffix stores.
[Argv theorems](../../../../Silmaril/Servers/Redis/PackedBitfieldArgv/Thms.lean) ·
[Unbatched theorems](../../../../Silmaril/Servers/Redis/WireHistory/PackedBitfields/Thms.lean) ·
[Clean EXEC theorems](../../../../Silmaril/Servers/Redis/WireExec/PackedBitfields/Thms.lean)

## Verification

```sh
lake build --wfail +Silmaril.Servers.Redis.WireExec.PackedBitfields.Thms \
  +Silmaril.Servers.Redis.Data.PackedBitfields.Checks +Silmaril.Servers.Redis.WireHistory.Checks \
  +Silmaril.Servers.Redis.WireExec.Bitmaps.Checks +Silmaril.Servers.Redis.WireExec.Bitmaps.Extended.Checks \
  +Silmaril.Servers.Redis.WireExec.Arrays.Thms +Silmaril.Servers.Redis.WireExec.Streams.Checks \
  +Silmaril.Servers.Redis.HashArgv.Checks
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/WirePackedBitfieldsAxioms.lean
python3 -B tests/servers/redis-data/check_wire_packed_bitfields.py
bash scripts/check-layout.sh
```

The live differential runs 76 commands per framing, including 63 packed
calls (35 BITFIELD and 28 BITFIELD_RO) and 13 inherited string, dense
bitmap, list, hash and sparse-array calls. It checks every sequential
reply and full store, then all pipeline and clean EXEC replies and both
final stores. A second connection checks the whole store before EXEC.
Each framing also checks four argv exclusions and four queue/arity probes.
The fixtures exercise NUL and numeric spelling, signed and unsigned width
and operand boundaries, scaled and unaligned offsets, mode reset and
switching, null slots, growth on FAIL, and error precedence. The live
comparisons are finite evidence. The Lean equivalences relate the framed
and typed models. [Fixture](../../../../tests/servers/redis-data/WirePackedBitfieldsDifferential.lean) ·
[Live harness](../../../../tests/servers/redis-data/check_wire_packed_bitfields.py) ·
[Axiom audit](../../../../tests/servers/redis-data/WirePackedBitfieldsAxioms.lean)

The full Redis OSS 8.12.0 release archive matched the SHA-256 in the
reference. The four files below matched the pinned source commit byte for
byte. [Full release archive](https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz)

| File | SHA-256 |
| --- | --- |
| `src/commands/bitfield.json` | `807456bac795ba16361c472badcb9e35b6f980e3dce8cf96b3e202d911fb7dce` |
| `src/commands/bitfield_ro.json` | `3a450dd6fcdbb678e5af451dd0c7fd6a1b89286039f9eb9f9edb0faaa65e7cd7` |
| `src/bitops.c` | `00a1136c8efdda74a98113017eb84494b9270105e9245e6ca5d4d99c03c94c32` |
| `src/util.c` | `6d86a19f0311ce76e07f30ef6d683132d9aa11e74a40e68542649ed39bc365c4` |
