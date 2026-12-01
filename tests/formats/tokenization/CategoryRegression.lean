module

import Silmaril.Formats.Tokenization.Category.Thms

open Silmaril.Formats.Tokenization CategoryTheory

/-! Regression checks for `Silmaril.Formats.Tokenization.Category`. -/

-- 1. Graph objects and graph morphisms

private def enc₁ : Bool → Bytes
  | false => [0]
  | true  => [1]

private def enc₂ : Bool → Bytes
  | false => [0, 0]
  | true  => [0, 1]

/-- Graph objects from equal encoders are definitionally equal. -/
example : graphObj enc₁ = graphObj enc₁ := rfl

/-- A graph morphism from a token permutation. -/
private def permMorphism : graphObj enc₁ ⟶ graphObj enc₁ :=
  graphHom Bool.not (fun t => by cases t <;> rfl)

example : permMorphism.fn = Bool.not := rfl

-- 2. listLiftFunctor maps graph objects to encodeList graph objects

example : listLiftFunctor.obj (graphObj enc₁) =
    ⟨List Bool, graph (encodeList enc₁)⟩ :=
  listLiftFunctor_graphObj_eq enc₁

-- 3. Preorder connection

example {R S : Family Bool} : R ≤ S ↔ Refines R S := le_iff_refines

/-- `meet_le_iff` matches `refines_meet_iff`. -/
example (R S T : Family Bool) : T ≤ meet R S ↔ T ≤ R ∧ T ≤ S := meet_le_iff

/-- `le_join_iff` matches `join_refines_iff`. -/
example (R S T : Family Bool) : join R S ≤ T ↔ R ≤ T ∧ S ≤ T := le_join_iff

-- 4. The list-lift functor lifts graph morphisms

example : (listLiftFunctor.map permMorphism).fn = List.map Bool.not :=
  listLiftFunctor_map_fn permMorphism

-- 5. Graph morphism characterization

/-- A morphism exists between graph objects iff the byte outputs commute. -/
example : (∃ g : graphObj enc₁ ⟶ graphObj enc₁, g.fn = Bool.not) ↔
    ∀ t : Bool, enc₁ (Bool.not t) = enc₁ t :=
  graphHom_iff Bool.not

-- 6. Locally-ordered structure: morphisms over `id` are refinements

example (R S : Family Bool) (h : Refines R S) :
    (TokenFamObj.homOfRefines h).fn = id := rfl

example (R S : Family Bool) :
    (∃ f : (⟨Bool, R⟩ : TokenFamObj) ⟶ ⟨Bool, S⟩, f.fn = id) ↔ Refines R S :=
  homOfRefines_id_iff
