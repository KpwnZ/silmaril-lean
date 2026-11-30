module

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Nested.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared

open Iris Iris.Std Iris.BI Iris.ProgramLogic Lifetime
open Operational (Location)
open Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private noncomputable def integerSharing : PointeeSharing GF where
  own := integerOwnership
  shared := integerShared
  shared_persistent := integerShared_persistent
  share κ tid l q F hF := integer_share κ tid l q F hF
  shorten κ κ' tid l := integer_shr_mono κ κ' tid l

/-- A typed integer client builds shared storage from an ordinary nested
unique borrow, then reads it with the active singleton local context. -/
theorem shared_nested_integer_client (l : Location) (κ : Lft) :
    ⊢ typedInstruction [] [(κ, [])]
      [.hasty (.lit (.loc l)) (uniqOwnership κ (uniqOwnership κ integerOwnership))]
      (.read .na1 (.lit (.loc l))) (fun v => [.hasty v.toExpr (shrOwnership (integerShared κ))]) := by
  let L : LocalCtx := [(κ, [])]
  have alive : LocalLifetimeAlive (GF := GF) [] L κ :=
    lctx_lft_alive_local [] L κ [] (by simp [L]) (by simp)
  have incl : LocalLifetimeIncl (GF := GF) [] L κ κ := by
    intro q
    iintro _ !> _
    iapply lft_incl_refl (GF := GF) G.atomicName κ
  iunfold typedInstruction
  iintro %tid #HLft #HE Hpool HL Hinput
  iapply fupd_wp
  let address : Value := .lit (.loc l)
  have addressExpr : address.toExpr = .lit (.loc l) := rfl
  have inputOwnership :=
    (type_ctx_value (GF := GF) tid address (uniqOwnership κ (uniqOwnership κ integerOwnership))).mp
  rw [addressExpr] at inputOwnership
  icases inputOwnership $$ Hinput with Howned
  have owned :
      uniqOwnership κ (uniqOwnership κ integerOwnership) tid [address] =
        bor G.atomicName G.intersectionName κ
          (ownedCells l (uniqOwnership κ integerSharing.own) tid) := rfl
  isimp only [owned] at Howned
  have hF : (↑lftN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  isimp only [← local_ctx_at_one ([(κ, [])] : LocalCtx)] at HL
  imod alive ⊤ 1 hF $$ HE HL with ⟨%q, Htok, Hreturn⟩
  imod share_uniq integerSharing κ κ tid l q ⊤ hF $$ HLft Howned Htok with ⟨Hshared, Htok⟩
  imod Hreturn $$ Htok with HL
  isimp only [local_ctx_at_one L] at HL
  imodintro
  ihave Hread := type_deref_shr_uniq_instr integerSharing [] L κ κ address.toExpr alive incl
  iunfold typedInstruction at Hread
  have sharedInt : integerSharing.shared κ = integerShared (GF := GF) κ := rfl
  isimp only [addressExpr, sharedInt] at Hread
  iapply Hread $$ %tid HLft HE Hpool HL [Hshared]
  have inputShared := (type_ctx_value (GF := GF) tid address (shrOwnership (uniqShared κ κ integerSharing))).mpr
  rw [addressExpr] at inputShared
  iapply inputShared
  have shared :
      shrOwnership (uniqShared κ κ (integerSharing (GF := GF))) tid [address] =
        uniqShared κ κ integerSharing tid l := rfl
  isimp only [shared]
  iexact Hshared

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
