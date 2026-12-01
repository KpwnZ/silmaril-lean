module

public import Silmaril.Formats.Tokenization.Category.Defs
import Silmaril.Proofs.Formats.Tokenization.Category

public section

namespace Silmaril.Formats.Tokenization

open CategoryTheory

/-!
# Theorems about the category of token families

Public theorems about `TokenFamObj`, `listLiftFunctor`, `graphObj` and
`graphHom`.  All proofs are delegated to
`Silmaril.Proofs.Formats.Tokenization.Category` via a plain (non-`public`)
import.
-/

/-! ## Preorder / partial order -/

/-- `Refines` is a partial order: antisymmetry by `funext` and `propext`. -/
theorem familyPartialOrder_antisymm {Token : Type} {R S : Family Token}
    (hRS : Refines R S) (hSR : Refines S R) : R = S :=
  Proofs.Formats.Tokenization.Category.familyPartialOrder_antisymm hRS hSR

/-- `meet` is the binary infimum: `T ≤ meet R S ↔ T ≤ R ∧ T ≤ S`. -/
theorem meet_le_iff {Token : Type} {R S T : Family Token} :
    T ≤ meet R S ↔ T ≤ R ∧ T ≤ S :=
  Proofs.Formats.Tokenization.Category.meet_le_iff

/-- `join` is the binary supremum: `join R S ≤ T ↔ R ≤ T ∧ S ≤ T`. -/
theorem le_join_iff {Token : Type} {R S T : Family Token} :
    join R S ≤ T ↔ R ≤ T ∧ S ≤ T :=
  Proofs.Formats.Tokenization.Category.le_join_iff

/-! ## `listLiftFunctor` -/

/-- `listLiftFunctor` is faithful: morphisms are determined by their token function. -/
instance : listLiftFunctor.Faithful :=
  Proofs.Formats.Tokenization.Category.listLiftFunctor_faithful

/-- The lifted graph object for `encodeList encode` agrees with
`listLiftFunctor` applied to the single-token graph object.
Categorical form of `lift_graph`. -/
theorem listLiftFunctor_graphObj_eq {Token : Type} (encode : Token → Bytes) :
    listLiftFunctor.obj (graphObj encode) =
      ⟨List Token, graph (encodeList encode)⟩ :=
  Proofs.Formats.Tokenization.Category.listLiftFunctor_graphObj_eq encode

/-- A morphism `f` of graph objects lifts to a morphism of their list-lifted
versions; the lifted underlying function is `List.map f.fn`. -/
theorem listLiftFunctor_graphHom {Token₁ Token₂ : Type} {enc₁ : Token₁ → Bytes}
    {enc₂ : Token₂ → Bytes} (f : Token₁ → Token₂) (h : ∀ t, enc₂ (f t) = enc₁ t) :
    (listLiftFunctor.map (graphHom f h)).fn = List.map f :=
  Proofs.Formats.Tokenization.Category.listLiftFunctor_graphHom f h

/-! ## Graph morphism characterization -/

/-- A token function `f` gives a morphism `graphObj enc₁ ⟶ graphObj enc₂`
exactly when `enc₂ (f t) = enc₁ t` for all tokens `t`. -/
theorem graphHom_iff {Token₁ Token₂ : Type} {enc₁ : Token₁ → Bytes} {enc₂ : Token₂ → Bytes}
    (f : Token₁ → Token₂) :
    (∃ g : graphObj enc₁ ⟶ graphObj enc₂, g.fn = f) ↔ ∀ t, enc₂ (f t) = enc₁ t :=
  Proofs.Formats.Tokenization.Category.graphHom_iff f

/-- Morphisms over `id` are exactly the refinements.  This witnesses the
locally-ordered structure: `Refines R S` iff there is an identity-on-tokens
morphism `(Token, R) ⟶ (Token, S)`. -/
theorem homOfRefines_id_iff {Token : Type} {R S : Family Token} :
    (∃ f : (⟨Token, R⟩ : TokenFamObj) ⟶ ⟨Token, S⟩, f.fn = id) ↔ Refines R S :=
  Proofs.Formats.Tokenization.Category.homOfRefines_id_iff

end Silmaril.Formats.Tokenization
