module

import Silmaril.Formats.Tokenization.Category.Thms

open Silmaril.Formats.Tokenization CategoryTheory

/-! Regression checks for `Silmaril.Formats.Tokenization.Category`. -/

-- 1. Graph objects and graph morphisms

/-- Natural Bool encoder: false ↦ [0], true ↦ [1]. -/
private def enc₁ : Bool → Bytes
  | false => [0]
  | true  => [1]

/-- Swapped Bool encoder: false ↦ [1], true ↦ [0]. -/
private def enc₂ : Bool → Bytes
  | false => [1]
  | true  => [0]

/-- Graph objects from equal encoders are definitionally equal. -/
example : graphObj enc₁ = graphObj enc₁ := rfl

/-- `Bool.not` gives a morphism `graphObj enc₁ ⟶ graphObj enc₂` because
the encoders commute: `enc₂ (Bool.not t) = enc₁ t` for each `t`.
  - `t = false`: `enc₂ (Bool.not false) = enc₂ true = [0] = enc₁ false` ✓
  - `t = true`:  `enc₂ (Bool.not true)  = enc₂ false = [1] = enc₁ true` ✓  -/
private def permMorphism : graphObj enc₁ ⟶ graphObj enc₂ :=
  graphHom Bool.not (fun t => by cases t <;> rfl)

example : permMorphism.fn = Bool.not := rfl

-- 2. listLiftFunctor maps graph objects to encodeList graph objects

example : listLiftFunctor.obj (graphObj enc₁) =
    ⟨List Bool, graph (encodeList enc₁)⟩ :=
  listLiftFunctor_graphObj_eq enc₁

-- 3. Preorder connection

example {R S : Family Bool} : R ≤ S ↔ Refines R S := le_iff_refines

/-- `le_meet_iff` matches `refines_meet_iff` (Mathlib `le_inf_iff` convention). -/
example (R S T : Family Bool) : T ≤ meet R S ↔ T ≤ R ∧ T ≤ S := le_meet_iff

/-- `join_le_iff` matches `join_refines_iff` (Mathlib `sup_le_iff` convention). -/
example (R S T : Family Bool) : join R S ≤ T ↔ R ≤ T ∧ S ≤ T := join_le_iff

-- 4. The list-lift functor lifts graph morphisms

example : (listLiftFunctor.map permMorphism).fn = List.map Bool.not :=
  listLiftFunctor_map_fn permMorphism

-- 5. Graph morphism characterization

/-- A morphism exists between graph objects iff the byte outputs commute. -/
example : (∃ g : graphObj enc₁ ⟶ graphObj enc₂, g.fn = Bool.not) ↔
    ∀ t : Bool, enc₂ (Bool.not t) = enc₁ t :=
  graphHom_iff Bool.not

-- 6. Locally-ordered fiber: morphisms over `id` are refinements

example (R S : Family Bool) (h : Refines R S) :
    (TokenFamObj.homOfRefines h).fn = id := rfl

example (R S : Family Bool) :
    (∃ f : (⟨Bool, R⟩ : TokenFamObj) ⟶ ⟨Bool, S⟩, f.fn = id) ↔ Refines R S :=
  homOfRefines_id_iff

-- 7. Sequential composition / relational action of lift

/-- `lift R []` is the identity: accepts only the empty bytestring. -/
example (R : Family Bool) : lift R [] = (· = []) := lift_nil_seqComp R

/-- `lift R (w₁ ++ w₂)` decomposes as `seqComp` of the two parts. -/
example (R : Family Bool) (w₁ w₂ : List Bool) :
    lift R (w₁ ++ w₂) = seqComp (lift R w₁) (lift R w₂) :=
  lift_append_seqComp R w₁ w₂

/-- `seqComp` identity laws. -/
example (P : Bytes → Prop) : seqComp (· = []) P = P := seqComp_nil_left P
example (P : Bytes → Prop) : seqComp P (· = []) = P := seqComp_nil_right P

/-- `seqComp` is associative. -/
example (P Q R : Bytes → Prop) :
    seqComp (seqComp P Q) R = seqComp P (seqComp Q R) := seqComp_assoc P Q R

/-- Graph compatibility: `lift (graph enc) w` accepts exactly `encodeList enc w`. -/
example (w : List Bool) : lift (graph enc₁) w = graph (encodeList enc₁) w :=
  lift_graph_seqComp enc₁ w
