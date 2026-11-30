module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
public import Silmaril.Semantics.Brookes.Divergence.Composition.Defs

@[expose] public section

namespace Silmaril.Semantics.Brookes.Divergence.Machine.WeakSimulation

universe r d x y z w i

/-- Both controls and the rank are in the same phase of a bind. -/
inductive BindRel {R : Type r} {S : Type d} {X : Type x} {Y : Type y} {Z : Type z} {W : Type w}
    (first : R → X → Y → Prop) (next : S → Z → W → Prop) :
    (R ⊕ S) → (X ⊕ Z) → (Y ⊕ W) → Prop where
  | first {rank x y} (h : first rank x y) : BindRel first next (.inl rank) (.inl x) (.inl y)
  | next {rank z w} (h : next rank z w) : BindRel first next (.inr rank) (.inr z) (.inr w)

/-- Both controls and the rank belong to the same member of a dependent machine family. -/
inductive FamilyRel {I : Type i} {R : I → Type r} {X : I → Type x} {Y : I → Type y}
    (relates : (a : I) → R a → X a → Y a → Prop) :
    PSigma R → Sigma X → Sigma Y → Prop where
  | member {a rank x y} (h : relates a rank x y) : FamilyRel relates ⟨a, rank⟩ ⟨a, x⟩ ⟨a, y⟩

end Silmaril.Semantics.Brookes.Divergence.Machine.WeakSimulation
