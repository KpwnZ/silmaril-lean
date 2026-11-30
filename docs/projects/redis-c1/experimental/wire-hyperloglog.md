# Bounded PFADD wire replay and clean EXEC

This experimental profile adds `PFADD key [element ...]` to the cumulative
Redis OSS 8.12.0 wire router after [packed bitfields](wire-packed-bitfields.md).
`HllArgv` folds the ASCII command name and matches the entire folded token.
The key and elements are opaque bytes, including empty arguments, NULs and
embedded CRLF. Key-only PFADD is admitted. Keyless PFADD is an argv rejection
with the following bytes intact. The prior router profiles remain available.

## Handler and replay

`WireHistory.HyperLogLog` and `WireExec.HyperLogLog` take a fixed
`sparseMaxBytes` parameter for the replay. Redis configures it through
`hll-sparse-max-bytes` (default 3000, LP64 range 0 through 2⁶³ − 1).
The setting controls promotion on sparse growth and is independent of the
framing and bulk limits. A newly created key-only HLL starts sparse even at
limit 0. With an empty element, the first update of a fresh HLL reaches 21
sparse bytes, including its header. It promotes at limit 20 and fits at
limit 21. A rank above 32 promotes independently of the sparse limit.

The handler observes integer replies and the complete typed store, including
the exact string encoding, registers and header cache bits. String lookup
precedes HLL header validation. A non-string key gives the shared
`.wrongType` error. An invalid HLL header gives
`.invalidHyperLogLogString`, including for key-only calls. Each error leaves
the store at its slot intact. Key-only PFADD on an existing HLL with a valid
header returns 0 without inspecting sparse opcodes.

For a call with elements, sparse opcodes must consume the whole payload
and span exactly 16384 registers. Truncated or incorrectly sized payloads
under a valid sparse header yield `none` from the typed step. Redis scans
the touched prefix and may succeed or discover corruption after earlier
updates. That behavior is outside this model. Dense HLL strings require a
16-byte header and exactly 12288 payload bytes.

The shared clean EXEC decoder checks framing, admission, slot IDs and
recorded reply shape. Execution requires a legal transition at every FIFO
position against the store produced by preceding slots. The PFADD slot
theorem preserves the partial result, so a missing typed transition admits
no reply or ending store for that slot. An ordinary handler error stays in
its original slot and later slots execute against the error's unchanged
store. `replay_exec` identifies the queued frame IDs, requests, exact logical
replies and final store. `decodeFrame_iff` preserves the suffix for both
admission and argv rejection, and unbatched replay keeps the original
operation IDs and the complete outcome.

[Typed guards](../../../../Silmaril/Servers/Redis/Data/HyperLogLog/Thms.lean) ·
[Argv](../../../../Silmaril/Servers/Redis/HllArgv/Thms.lean) ·
[History](../../../../Silmaril/Servers/Redis/WireHistory/HyperLogLog/Thms.lean) ·
[EXEC](../../../../Silmaril/Servers/Redis/WireExec/HyperLogLog/Thms.lean) ·
[Kernel witnesses](../../../../Silmaril/Servers/Redis/WireExec/HyperLogLog/Checks.lean)

## Bounds and coverage

The inherited inline profile bounds the prefix before LF at 65,536 octets,
including any CR. Raw inline bytes are non-NUL ASCII, with quoting and
escapes for binary arguments. The positive RESP2 multibulk profile requires
canonical counts and CRLF, with at most 2,147,483,647 arguments and 512 MiB
per bulk. PFADD adds one variadic argv shape and uses those framing bounds.
The mixed fixture uses a 1 MiB server bulk configuration and dense bitmaps.

Relative to the [reconciled #6553 snapshot](../reconciliation.md), the new
profile has 120 raw argv names (108 wired and 12 unwired), 106 cumulative
unbatched names, 108 clean EXEC names including MULTI and EXEC, and 110
cumulative typed entries across 13 of the 14 sequential shards. The
sequential model remains at 111 entries and 138 forms, and the overall
formal coverage remains 148 of 468 visible standalone-core entries.

LCS is the remaining sequential shard outside the cumulative typed
profile. Its six forms use the local index reply, the local non-string
error, and `Data.Lcs.Config` with `limits.maxBulkLen ≤ 4 * 2^32`. The
cumulative profile retains four typed-only score-bearing sorted-set
entries (`zadd`, `zcount`, `zmscore`, `zscore`). PFCOUNT, PFMERGE, PFDEBUG,
PFSELFTEST, score parsing, expiry, WATCH, dirty EXEC, RESP3, response
serialization, transport and VM are outside this increment. The upstream
C refinement count remains zero.

## Reproduction

```sh
lake build --wfail +Silmaril.Servers.Redis.WireExec.HyperLogLog.Checks \
                   +Silmaril.Servers.Redis.Data.HyperLogLog.Checks
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-data/WireHyperLogLogAxioms.lean
python3 -B tests/servers/redis-data/check_wire_hyperloglog.py
```

The kernel witnesses combine inline and multibulk frames in the same
workload, in both unbatched and EXEC replay. A sparse array write causes
the following PFADD's wrong-type error. A bad string gives the distinct
HLL header error. A later PFADD writes exact sparse bytes and a packed
bitfield read observes them. A separate witness rejects a purported
EXEC handler transition on truncated sparse data.

The differential uses the standalone Linux/amd64 image digest in
[reference.json](../reference.json). It compares 45 mixed sequential
replies and full key/type/value stores, a 45-frame pipeline and a 45-slot
clean EXEC for each encoding at limits 0, 20, 21, 3000 and 2⁶³ − 1.
It checks keyless rejection before queueing, whole-token selection,
the inclusive inline framing boundary, larger variadic calls, and
sparse-to-dense and hash rank boundaries. The harness includes key-only
PFADD on a truncated sparse payload. Nonempty updates on corrupt sparse
payloads are excluded from Redis comparisons. These are finite runtime
comparisons. The Lean theorems relate the framed and typed models.

[Lean fixture](../../../../tests/servers/redis-data/WireHyperLogLogDifferential.lean) ·
[Live harness](../../../../tests/servers/redis-data/check_wire_hyperloglog.py) ·
[Axiom audit](../../../../tests/servers/redis-data/WireHyperLogLogAxioms.lean)

## Source pin

The source is [Redis commit 215f2e33da9d](https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2).
The [8.12.0 full release archive](https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz)
has SHA-256 `e9d9fb3a6e62960f064f5281fcb42e99692d2c420701d151fbe4327ff57e30bd`.
These files agree byte-for-byte with the pinned commit.

| Source | SHA-256 |
| --- | --- |
| `src/commands/pfadd.json` | `37bec48050d3483ca10c26c60456ea06f3e9111cf14ed212fd10cc54ae8a5c76` |
| `src/hyperloglog.c` | `250a59b93ef0e0017f2ef529c0aff421df03660741adaa830a5316a19d6d1bb4` |
| `src/config.c` | `bf63952777c693589acb43897bf2ed35f3c652acb1012ae815b804fef3246dff` |
| `tests/unit/hyperloglog.tcl` | `4a3a1979fab3c6e842cfaa5d4e3866560764b47809ba29ed670780bec9ab871b` |
