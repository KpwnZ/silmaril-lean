module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.ClosedMain.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.ClosedSpawnJoin

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.ProgramLogic

/-- Semantic value typing at the frozen `fn(∅) → unit`. The worker
and library value typing, allocation, initialization, and cleanup
are all discharged within the proof. -/
theorem closed_spawn_join_main_typed {GF : BundledGFunctors} [TypeG GF] [TokenG GF] :
    TypedVal (GF := GF) closedSpawnJoinMain mainType :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.closed_spawn_join_main_typed

/-- Frozen Theorem 7.2 for the closed spawn-and-join program. The
general semantic soundness rule uses the local bundle with `spawnΣ`. -/
theorem closed_spawn_join_main_sound {reached : Config}
    (reach : Reaches ([entry closedSpawnJoinMain], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ e ∈ reached.1, PrimStep.NotStuck (e, reached.2) :=
  typed_val_soundness (GF := spawnTypeSigma) closed_spawn_join_main_typed reach

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
