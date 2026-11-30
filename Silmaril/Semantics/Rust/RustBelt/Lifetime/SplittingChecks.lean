module

import Silmaril.Semantics.Rust.RustBelt.Lifetime.Thms

namespace Silmaril.Semantics.Rust.RustBelt.Lifetime

open Iris Iris.Std Iris.Algebra Auth Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth IntersectionGhostMap))] [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))] [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

local bi (IProp GF)

/-- Both split borrows can be open at once. Close them with their own payloads
and use the recovered full token to end the lifetime and recover the conjunction. -/
theorem split_open_and_recover (P Q : IProp GF) :
    ⊢ ▷ (P ∗ Q) ={↑lftN}[∅]▷=∗ ▷ (P ∗ Q) := by
  iintro HPQ
  imod recursive_lifetime_ctx_init (GF := GF) (↑lftN) with ⟨%γa, %γ, #Hctx⟩
  imod recursive_lifetime_create γa γ (↑lftN) LawfulSet.subset_refl $$ Hctx with
    ⟨%a, Htok, #Hend⟩
  let κ : Lft := {a}
  imod bor_create γa γ κ iprop(P ∗ Q) _ LawfulSet.subset_refl $$ Hctx HPQ with ⟨Hbor, Hreturn⟩
  imod bor_sep γa γ κ P Q _ LawfulSet.subset_refl $$ Hctx Hbor with ⟨HP, HQ⟩
  let half := (1 : Qp).half
  have hf := (lft_tok_fractional (GF := GF) γa κ).fractional half half
  rw [Qp.half_add_half] at hf
  icases hf.mp $$ Htok with ⟨Hleft, Hright⟩
  imod bor_acc γa γ κ P half _ LawfulSet.subset_refl $$ Hctx HP Hleft with ⟨HP, HcloseP⟩
  imod bor_acc γa γ κ Q half _ LawfulSet.subset_refl $$ Hctx HQ Hright with ⟨HQ, HcloseQ⟩
  imod HcloseQ $$ HQ with ⟨_, Hright⟩
  imod HcloseP $$ HP with ⟨_, Hleft⟩
  ihave Htok := hf.mpr $$ [$Hleft $Hright]
  imod Hend $$ Htok with Hnext
  imodintro
  inext
  imod Hnext with Hd
  iapply Hreturn $$ Hd

/-- Extract a live existential and regain the original existential through
the receipt created before extraction. -/
theorem exists_open_and_recover (Φ : Nat → IProp GF) (witness : Nat) :
    ⊢ ▷ Φ witness ={↑lftN}[∅]▷=∗ ▷ (∃ x, Φ x) := by
  iintro HP
  imod recursive_lifetime_ctx_init (GF := GF) (↑lftN) with ⟨%γa, %γ, #Hctx⟩
  imod recursive_lifetime_create γa γ (↑lftN) LawfulSet.subset_refl $$ Hctx with
    ⟨%a, Htok, #Hend⟩
  let κ : Lft := {a}
  imod bor_create γa γ κ iprop(∃ x, Φ x) _ LawfulSet.subset_refl $$ Hctx [HP] with ⟨Hbor, Hreturn⟩
  · inext
    iexists witness
    iexact HP
  imod bor_exists γa γ κ Φ _ LawfulSet.subset_refl $$ Hctx Hbor with ⟨%x, Hbor⟩
  imod bor_acc γa γ κ (Φ x) 1 _ LawfulSet.subset_refl $$ Hctx Hbor Htok with ⟨HP, Hclose⟩
  imod Hclose $$ HP with ⟨_, Htok⟩
  imod Hend $$ Htok with Hnext
  imodintro
  inext
  imod Hnext with Hd
  iapply Hreturn $$ Hd

/-- A dead conjunction can be split, and splitting and existential
extraction both return borrows at the dead lifetime. -/
theorem split_and_extract_dead (P : IProp GF) (Φ : Nat → IProp GF) :
    ⊢ ▷ (P ∗ ∃ x, Φ x) ={↑lftN}[∅]▷=∗
      ∃ γa γ κ, lft_dead γa κ ∗ bor γa γ κ P ∗ ∃ x, bor γa γ κ (Φ x) := by
  iintro HP
  imod recursive_lifetime_ctx_init (GF := GF) (↑lftN) with ⟨%γa, %γ, #Hctx⟩
  imod recursive_lifetime_create γa γ (↑lftN) LawfulSet.subset_refl $$ Hctx with
    ⟨%a, Htok, #Hend⟩
  let κ : Lft := {a}
  imod bor_create γa γ κ iprop(P ∗ ∃ x, Φ x) _ LawfulSet.subset_refl $$ Hctx HP with ⟨Hbor, _⟩
  imod Hend $$ Htok with Hnext
  imodintro
  inext
  imod Hnext with #Hd
  imod bor_sep γa γ κ P iprop(∃ x, Φ x) _ LawfulSet.subset_refl $$ Hctx Hbor with ⟨HP, Hbor⟩
  imod bor_exists γa γ κ Φ _ LawfulSet.subset_refl $$ Hctx Hbor with Hresult
  imodintro
  iexists γa, γ, κ
  iframe Hd HP Hresult

end Silmaril.Semantics.Rust.RustBelt.Lifetime
