module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.AllocMoveDelete.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.AllocMoveDelete
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.ProgramLogic

/-- Semantic value typing at the frozen `fn(∅) → unit` entry type. The source
starts unallocated. Initialization establishes the ownership moved by
[`read_own_move`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L238-246),
then `type_delete` frees the moved-from storage. -/
theorem alloc_move_delete_main_typed {GF : BundledGFunctors} [TypeG GF] :
    TypedVal (GF := GF) allocMoveDeleteMain mainType :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.alloc_move_delete_main_typed

/-- Theorem 7.2 for this main, through the actual entry call with `exitCont` and
the closed `typeSigma` initialization from frozen
[`soundness.v:23–57,63–70`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/soundness.v#L23-70). -/
theorem alloc_move_delete_main_sound {reached : Config}
    (reach : Reaches ([entry allocMoveDeleteMain], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ e ∈ reached.1, PrimStep.NotStuck (e, reached.2) :=
  typed_val_soundness_closed alloc_move_delete_main_typed reach

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
