# CPS caller adapter for growing pools

`CPS.Growing.At m plan reads` is the growing bridge's existing
`AtCaller (CPS.Phase m plan reads)`. It reads slot zero and the actual shared
states of the two pools. `of_fixed` extracts it from `CPS.Related` after
entry and extracts `AtPrefix` when the literal-entry countdown is positive.
`AtPrefix` uses `PrefixPairFor m (CPS.Phase m plan reads)`. `at_handoff`
consumes its zero-length witness. `activation` consumes the exact
`CPS.Frame m plan reads [] []` after unwind at `m.restFT` and `m.restFS`.

`progress`, `step`, and `returns_observed` instantiate the growing bridge's
generic caller operations with `CPS.physical_caller`. `step` consumes an
actual `Fork.Step` at slot zero, proves its spawn list empty, and replays
the match as `Fork.Finite.Steps` at slot zero in the original source pool.
It preserves every unselected slot and each certified peer byte and tree
outside the plan. An omitted source selection strictly lowers
`physicalRank target 0`. Returns carry the existing `Observes` witness,
including publication and the ended parent call. `local_progress` and
`local_step` use `CPS.advance` directly. Every finite CPS residual before
the activation tail supplies its own progress and exactly one ordinary
source selection.

`peer_effect` takes the existing `PeerEffect` on physical states and the
unchanged slot-zero lookups. It transports the entire caller frame through
a paired overwrite certified by `CPS.Away plan` and
`PhaseScheduler.Peer.Policy`. `peer_append` transports the same phase
proof through `Fork.replaceAndAppend` at positive indices with identical
shared states. The owner map, live protectors and pending scope evidence
therefore stay with the original caller. `peer_birth` accepts the existing
`Fork.Family.Birth program (j + 1) child` certificate.

`three_scope_peer_close` checks paired physical peer births while three
scopes are live, then the original peers' paired writes and a selected
inner close. It checks the three-scope resource proof after birth and
after the write, and the actual matched close keeps both noncaller slots
at their indices. The check starts with a certified three-live CPS close
frame.

## Interface for the growing scheduler

The current `ProtectedBridge.PositionedFrames` and
`ProtectedBridge.growing_operations_in` specialize to the one-reborrow
caller. For CPS, the caller component is `At` or a positive `AtPrefix`,
using `CPS.Programs` for `Tree.runtime m site` or the actual cyclic-loop
program tables. `CPS.Away plan` has to accompany the current and
eventual peer footprints through the existing split policy. The generic
`ProtectedBridge.view_position` applies to the CPS phase where its
legacy spin view is used. The optional spin and parked cyclic views need
the same slot-zero and state equalities in their respective callers.

The full `progress` and `step` wrappers consume
`Fork.Finite.Safe m.sourceProgram source` and
`OrdinaryReplay m source`. The latter is a
`ProtectedBridge.ReplayNoFork` proof for the actual source slot and
shared state. The current source replay grammar specializes helper
dispatch to the one-scope caller, so its no-fork closure still needs
to be connected to the plan's helpers and the activation tail.
`local_step` covers the enabled CPS residuals directly. Progress during
the positive literal prefix, the peer frame and plan transport, view
reassembly, and all-slot returns remain operations of
`Tree.OperationsFor` and the cyclic scheduler.

[Adapter theorem header](../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Readers/Loop/Scoped/Protected/CPS/Growing/Thms.lean) · [Finite CPS caller and frozen anchors](pldi25-example18-protector-cps.md)
