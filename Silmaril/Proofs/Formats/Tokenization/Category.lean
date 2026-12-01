module

public import Silmaril.Formats.Tokenization.Category.Defs

public section

namespace Silmaril.Proofs.Formats.Tokenization.Category

open Silmaril.Formats.Tokenization CategoryTheory

/-! ## Preorder / partial order -/

theorem familyPartialOrder_antisymm {Token : Type} {R S : Family Token}
    (hRS : Refines R S) (hSR : Refines S R) : R = S :=
  refines_antisymm hRS hSR

theorem meet_le_iff {Token : Type} {R S T : Family Token} :
    T ≤ meet R S ↔ T ≤ R ∧ T ≤ S :=
  refines_meet_iff

theorem le_join_iff {Token : Type} {R S T : Family Token} :
    join R S ≤ T ↔ R ≤ T ∧ S ≤ T :=
  join_refines_iff

/-! ## `listLiftFunctor` faithfulness -/

instance listLiftFunctor_faithful : listLiftFunctor.Faithful where
  map_injective {X Y} f g h := by
    apply TokenFamObj.Hom.ext
    funext x
    have : (listLiftFunctor.map f).fn [x] = (listLiftFunctor.map g).fn [x] :=
      congrFun (congrArg TokenFamObj.Hom.fn h) [x]
    simp only [listLiftFunctor_map_fn, List.map_cons, List.map_nil] at this
    exact List.cons.inj this |>.1

/-! ## Graph object theorems -/

theorem listLiftFunctor_graphObj_eq {Token : Type} (encode : Token → Bytes) :
    listLiftFunctor.obj (graphObj encode) =
      ⟨List Token, graph (encodeList encode)⟩ := by
  show ⟨List Token, lift (graph encode)⟩ = ⟨List Token, graph (encodeList encode)⟩
  rw [lift_graph encode]

theorem listLiftFunctor_graphHom {Token₁ Token₂ : Type} {enc₁ : Token₁ → Bytes}
    {enc₂ : Token₂ → Bytes} (f : Token₁ → Token₂) (h : ∀ t, enc₂ (f t) = enc₁ t) :
    (listLiftFunctor.map (graphHom f h)).fn = List.map f := rfl

/-! ## Graph morphism characterization -/

theorem graphHom_iff {Token₁ Token₂ : Type} {enc₁ : Token₁ → Bytes} {enc₂ : Token₂ → Bytes}
    (f : Token₁ → Token₂) :
    (∃ g : graphObj enc₁ ⟶ graphObj enc₂, g.fn = f) ↔ ∀ t, enc₂ (f t) = enc₁ t := by
  constructor
  · rintro ⟨g, rfl⟩ t
    exact (g.preserves (show (enc₁ t : Bytes) = enc₁ t from rfl)).symm
  · exact fun h => ⟨graphHom f h, rfl⟩

theorem homOfRefines_id_iff {Token : Type} {R S : Family Token} :
    (∃ f : (⟨Token, R⟩ : TokenFamObj) ⟶ ⟨Token, S⟩, f.fn = id) ↔ Refines R S :=
  ⟨fun ⟨f, hf⟩ ⦃t bs⦄ ht => hf ▸ f.preserves ht,
   fun h => ⟨TokenFamObj.homOfRefines h, rfl⟩⟩

end Silmaril.Proofs.Formats.Tokenization.Category
