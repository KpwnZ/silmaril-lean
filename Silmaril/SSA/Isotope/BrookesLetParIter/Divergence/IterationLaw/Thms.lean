module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Thms

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw

open LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {b : LetParIter.Tm ν Instr (n + 1)}
  {A B : SCType}

/-- The existing finite SC soundness theorem applies to the same machines
that the iteration-law comparisons use. -/
theorem completed_of_equiv {t u : LetParIter.Tm ν Instr n}
    {dt : Parallel.Derivation Instr Γ β t B} {du : Parallel.Derivation Instr Γ β u B}
    (h : LetParIter.Equiv (⊥ : Bool) Γ dt du) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower dt γ ρ).completed = (lower du γ ρ).completed := by
  rw [completed_lower, completed_lower]
  exact BrookesLetParIter.sound h γ ρ

theorem iterBind_completed (da : Parallel.Derivation Instr Γ β a A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (folded da db) γ ρ).completed = (lower (bound da db) γ ρ).completed :=
  completed_of_equiv (.iterBind da db) γ ρ

theorem iterFixpoint_completed (da : Parallel.Derivation Instr Γ β a A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (folded da db) γ ρ).completed = (lower (unfolded da db) γ ρ).completed :=
  completed_of_equiv (.iterFixpoint da db) γ ρ

theorem iterUniformity_completed {h b' : LetParIter.Tm ν Instr (n + 1)} {A' : SCType}
    (da : Parallel.Derivation Instr Γ β a A)
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (hp : Parallel.Pure (⊥ : Bool) h)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (square : LetParIter.Equiv (⊥ : Bool) Γ
      (LetParIter.Typing.uniformityLeft db dh) (LetParIter.Typing.uniformityRight db' dh))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (folded da db) γ ρ).completed = (lower (mapped da dh db') γ ρ).completed :=
  completed_of_equiv (.iterUniformity da dh hp db db' square) γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw
