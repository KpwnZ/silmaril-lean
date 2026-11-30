module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Uniformity.Defs
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Uniformity.Comparison

/-! # Exact native LetIter uniformity under SC interference -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native

open LetIter.LocallyNameless (Pure)
open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)
open LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {a : LetIter.LocallyNameless.Tm ν Instr n} {h b b' : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
  {A A' B : SCType}

/-- The actual constructor square gives the ranked loop comparison once
its instantiated side agrees with evaluation at the pure map's value. -/
theorem iterUniformity_compares_of (ha : HasType Instr Γ β a A)
    (hh : HasType Instr Γ (.snoc β A) h A') (hp : Pure (⊥ : Bool) h)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A))
    (hb' : HasType Instr Γ (.snoc β A') b' (coprod B A'))
    (square : Deriv (⊥ : Bool) Γ (.case hb (.inl HasType.newest) (.inr hh.underBinder))
      (hb'.underBinder.instantiate hh))
    (ih : Compares square) (subst : UniformitySubstitution hh hb') :
    Compares (.iterUniformity ha hh hp hb hb' square) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Uniformity.iterUniformity_compares_of
    ha hh hp hb hb' square ih subst

/-- The exact uniformity endpoints then agree on completed words, productive
prefix families and silent divergence in every finite parallel context. -/
theorem iterUniformity_parallelEquivalent_of (ha : HasType Instr Γ β a A)
    (hh : HasType Instr Γ (.snoc β A) h A') (hp : Pure (⊥ : Bool) h)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A))
    (hb' : HasType Instr Γ (.snoc β A') b' (coprod B A'))
    (square : Deriv (⊥ : Bool) Γ (.case hb (.inl HasType.newest) (.inr hh.underBinder))
      (hb'.underBinder.instantiate hh))
    (ih : Compares square) (subst : UniformitySubstitution hh hb')
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    let p := lowerNative (.iter ha hb) γ ρ
    let q := lowerNative (.iter (.let₁ ha hh) hb') γ ρ
    p.machine.ParallelEquivalent p.entry q.machine q.entry :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Uniformity.iterUniformity_parallelEquivalent_of
    ha hh hp hb hb' square ih subst γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native
