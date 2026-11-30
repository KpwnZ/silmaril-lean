module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Fork.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Iris Iris.BI Iris.Std

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem alloc_child_pool (E : CoPset) (parent : NaInvPoolName) :
    NonAtomicInvariant.own (GF := GF) parent ⊤ ⊢ |={E}=>
      ∃ child : NaInvPoolName, ⌜child ≠ parent⌝ ∗
        NonAtomicInvariant.own parent ⊤ ∗ NonAtomicInvariant.own child ⊤ := by
  iintro Hparent
  imod NonAtomicInvariant.alloc (GF := GF) with ⟨%child, Hchild⟩
  by_cases eq : child = parent
  · subst child
    ihave %disj := NonAtomicInvariant.own_disjoint (GF := GF) $$ Hparent Hchild
    exact (disj Pos.xH ⟨CoPset.mem_full, CoPset.mem_full⟩).elim
  · imodintro
    iexists child
    iframe Hparent Hchild
    ipureintro
    exact eq

theorem box_ownership_send (size : Nat) (own : Ownership GF)
    (send : ∀ sender receiver vs, own sender vs ⊢ own receiver vs)
    (sender receiver : NaInvPoolName) (vs : List Value) :
    boxOwnership size own sender vs ⊢ boxOwnership size own receiver vs := by
  unfold boxOwnership
  split
  · iintro ⟨Hcells, Hfree⟩
    isplitr [Hfree]
    · inext
      icases Hcells with ⟨%contents, Hmap, Hown⟩
      iexists contents
      iframe Hmap
      iapply send sender receiver contents $$ Hown
    · iexact Hfree
  · exact .rfl

theorem type_fork_instr (E : ExternalCtx) (L : LocalCtx) (rest : TypeCtx GF)
    (arg : Value) (own : Ownership GF) (child : Expr)
    (send : ∀ sender receiver vs, own sender vs ⊢ own receiver vs)
    (typed : ⊢ typedBody E [] [] [.hasty arg.toExpr own] child) :
    ⊢ typedInstruction E L (.hasty arg.toExpr own :: rest) (.fork child) (fun _ => rest) := by
  iunfold typedInstruction
  iintro %parent #HLft #HE Hparent HL HT
  iunfold typeCtx at HT
  icases HT with ⟨Harg, Hrest⟩
  ihave Hown := (type_ctx_value parent arg own).mp $$ [Harg]
  · iunfold typeCtx
    iframe Harg
    iunfold typeCtx
    itrivial
  iapply wp_fork_fupd ⊤ child
  inext
  imod alloc_child_pool ⊤ parent $$ Hparent with ⟨%tid, %_, Hparent, Hchild⟩
  imodintro
  isplitl [Hown Hchild]
  · ihave Htyped := typed
    iunfold typedBody at Htyped
    iapply Htyped $$ %tid HLft HE Hchild [] [] [Hown]
    · iunfold localCtx
      itrivial
    · iunfold contCtx
      iintro %entry %mem
      exact (List.not_mem_nil mem).elim
    · iapply (type_ctx_value tid arg own).mpr
      iapply send parent tid [arg] $$ Hown
  · iframe

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
