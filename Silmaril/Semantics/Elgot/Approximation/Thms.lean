module

public import Silmaril.Semantics.Elgot.Approximation.Defs
public import Silmaril.Semantics.Domain.Kleene

public section

namespace Silmaril.Elgot.OrderedKleisli

universe u

variable {M : Type u → Type u} [Monad M]

section
variable {A B : Type u}
  [∀ X : Type u, LE (M X)] [∀ X : Type u, OrderBot (M X)]

@[simp] theorem bottomApprox_zero (f : A → M (B ⊕ A)) (x : A) :
    bottomApprox f 0 x = ⊥ := rfl

theorem bottomApprox_succ (f : A → M (B ⊕ A)) (n : Nat) (x : A) :
    bottomApprox f (n+1) x = f x >>= Sum.elim pure (bottomApprox f n) :=
  congrFun (Function.iterate_succ_apply' (unfoldLoop f) n _) x

end

section

open OmegaCompletePartialOrder Silmaril.Semantics.Domain

variable [∀ X : Type u, OmegaCompletePartialOrder (M X)] [∀ X : Type u, OrderBot (M X)] [Iterate M]

/-- The existing domain-theoretic Kleene fixpoint gives the pointwise
supremum law whenever it computes the chosen iteration. -/
theorem bottomIteration_of_kleene
    (continuous : ∀ {X Y : Type u} (f : X → M (Y ⊕ X)), ωScottContinuous (unfoldLoop f))
    (agrees : ∀ {X Y : Type u} (f : X → M (Y ⊕ X)),
      iter f = fix (ContinuousHom.ofFun _ (continuous f))) :
    BottomIteration (M := M) := by
  intro X Y f x
  rw [agrees f]
  let step : (X → M Y) →𝒄 (X → M Y) := ContinuousHom.ofFun _ (continuous f)
  let chain := kleeneChain (step : (X → M Y) →o (X → M Y))
  change IsLUB (Set.range (chain.map (Pi.evalOrderHom x))) (ωSup chain x)
  exact isLUB_range_ωSup (chain.map (Pi.evalOrderHom x))


end
end Silmaril.Elgot.OrderedKleisli
