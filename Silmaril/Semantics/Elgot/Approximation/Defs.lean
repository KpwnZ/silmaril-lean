module

public import Silmaril.Semantics.Elgot.Defs
public import Mathlib.Order.Bounds.Basic

/-! # Finite bottom unfoldings of Kleisli iteration -/

@[expose] public section

namespace Silmaril.Elgot.OrderedKleisli

universe u

variable {M : Type u → Type u} [Monad M] {A B : Type u}

/-- The ordinary Kleisli unfolding with the result summand on the left. -/
def unfoldLoop (f : A → M (B ⊕ A)) (k : A → M B) : A → M B :=
  fun a => f a >>= Sum.elim pure k

variable [∀ X : Type u, LE (M X)] [∀ X : Type u, OrderBot (M X)]

/-- The nth unfolding starts with the least computation at every state. -/
def bottomApprox (f : A → M (B ⊕ A)) (n : Nat) : A → M B :=
  (unfoldLoop f)^[n] fun _ => ⊥

section
variable [Iterate M]

/-- The chosen Kleisli iteration at each state is the least upper bound
of its finite bottom unfoldings. This states the needed supremum law
without requiring an order structure on unrelated categorical homs. -/
def BottomIteration : Prop :=
  ∀ {X Y : Type u} (f : X → M (Y ⊕ X)) (x : X),
    IsLUB (Set.range (fun n => bottomApprox f n x)) (iter f x)

end

end Silmaril.Elgot.OrderedKleisli
