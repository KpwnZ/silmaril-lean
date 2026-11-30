module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Defs
public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Defs

/-! # The substitution premise of native iteration uniformity -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native

open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {h b' : LetIter.LocallyNameless.Tm ν Instr (n + 1)} {A A' B : SCType}

/-- Substituting the pure state map into the renamed body is equivalent to
supplying its silent return value in the original bound environment. This
is the right side of the square in `Deriv.iterUniformity`. -/
def UniformitySubstitution (hh : HasType Instr Γ (.snoc β A) h A')
    (hb' : HasType Instr Γ (.snoc β A') b' (coprod B A')) : Prop :=
  ∀ (γ : CtxDen Γ) (ρ : BoundDen β) (x : value A) {steps : Nat} {y : value A'},
    let p := lowerNative hh γ (ρ, x)
    p.machine.SilentReturn p.entry steps y →
      (lowerNative (hb'.underBinder.instantiate hh) γ (ρ, x)).MutuallySimulates
        (lowerNative hb' γ (ρ, y))

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native
