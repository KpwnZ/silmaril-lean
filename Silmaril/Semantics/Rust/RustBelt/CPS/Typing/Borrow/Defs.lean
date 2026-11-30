module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Iris Iris.BI Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

/-- The ownership assertion `freeable_sz n size l` from
[`own.v:12–17`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L12-17). -/
def freeableSize (n size : Nat) (l : Location) : IProp GF :=
  match size, n with
  | 0, _ => iprop(True)
  | _ + 1, 0 => iprop(False)
  | s + 1, m + 1 =>
      freeable l ⟨(↑(s + 1) : Rat) / ↑(m + 1),
        Rat.div_pos (by exact_mod_cast Nat.succ_pos s) (by exact_mod_cast Nat.succ_pos m)⟩ (s + 1)

/-- The ownership projection of
[`own_ptr n ty`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L49-62).
The pointee and the freeability assertion each have their own later. -/
noncomputable def ownPtrOwnership (n size : Nat) (own : Ownership GF) : Ownership GF
  | tid, [.lit (.loc l)] => iprop(▷ ownedCells l own tid ∗ ▷ freeableSize n size l)
  | _, _ => iprop(False)

/-- Lifetime inclusion derivable from the local and external contexts
(`lft_contexts.v:89–90`). -/
def LocalLifetimeIncl (E : ExternalCtx) (L : LocalCtx) (κ κ' : Lft) : Prop :=
  ∀ q : Qp, localCtxAt (GF := GF) q L ⊢ □ (externalCtx E -∗ lft_incl G.atomicName κ κ')

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow
