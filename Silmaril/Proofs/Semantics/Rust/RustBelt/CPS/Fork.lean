module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS

open Silmaril.Semantics.Rust.RustBelt.CPS
open Iris Iris.BI Iris.ProgramLogic

variable {GF : BundledGFunctors} [LRustG GF]
local bi (IProp GF)

theorem wp_fork_fupd (E : CoPset) (child : Expr) (post : Value → IProp GF) :
    (▷ |={E}=> (WP child {{ _v, True }} ∗ post (.lit .poison))) ⊢
      WP (Expr.fork child) @ E {{ post }} := by
  iintro Hfork
  iapply wp_lift_atomic_step (show (Expr.fork child).toValue = none from rfl)
  iintro %heap %_ %_ %_ %_ Hheap
  have base : BaseStep.Reducible (Expr.fork child, heap) :=
    ⟨[], .lit .poison, heap, [child], rfl, .fork⟩
  imodintro
  isplitr
  · ipureintro
    exact EctxLanguage.primStep_reducible_of_baseStep_reducible base
  inext
  iintro %_ %_ %_ %step _
  obtain ⟨_, head⟩ := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible base step
  cases head with
  | control step => cases step
  | fork =>
    imod Hfork with ⟨Hchild, Hparent⟩
    imodintro
    isplitl [Hheap]
    · iexact Hheap
    isplitl [Hparent]
    · iexists (Value.lit .poison)
      isplit
      · ipureintro; rfl
      · iexact Hparent
    · iapply BI.BigSepL.bigSepL_singleton
      iexact Hchild

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS
