module

public import Silmaril.Formats.Tokenization.Category.Defs
import Silmaril.Proofs.Formats.Tokenization.Category

public section

namespace Silmaril.Formats.Tokenization

open CategoryTheory

/-!
# Theorems about the category of token families

Public theorems about `TokenFamObj`, `listLiftFunctor`, `graphObj`, `graphHom`,
and the `seqComp` relational-composition structure.  All proofs are delegated to
`Silmaril.Proofs.Formats.Tokenization.Category` via a plain (non-`public`) import.
-/

/-! ## Preorder / partial order -/

/-- `Refines` is a partial order: antisymmetry by `funext` and `propext`. -/
theorem familyPartialOrder_antisymm {Token : Type} {R S : Family Token}
    (hRS : Refines R S) (hSR : Refines S R) : R = S :=
  Proofs.Formats.Tokenization.Category.familyPartialOrder_antisymm hRS hSR

/-- `meet` is the binary infimum: `T ≤ meet R S ↔ T ≤ R ∧ T ≤ S`.
(Name follows Mathlib `le_inf_iff` convention: the `≤ meet` is on the left.) -/
theorem le_meet_iff {Token : Type} {R S T : Family Token} :
    T ≤ meet R S ↔ T ≤ R ∧ T ≤ S :=
  Proofs.Formats.Tokenization.Category.le_meet_iff

/-- `join` is the binary supremum: `join R S ≤ T ↔ R ≤ T ∧ S ≤ T`.
(Name follows Mathlib `sup_le_iff` convention: the `join ≤` is on the left.) -/
theorem join_le_iff {Token : Type} {R S T : Family Token} :
    join R S ≤ T ↔ R ≤ T ∧ S ≤ T :=
  Proofs.Formats.Tokenization.Category.join_le_iff

/-! ## `listLiftFunctor` -/

/-- `listLiftFunctor` is faithful: morphisms are determined by their token function. -/
instance : Functor.Faithful listLiftFunctor :=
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

/-- `Refines R S` iff there is an identity-on-tokens morphism `(Token, R) ⟶ (Token, S)`.
The fiber over a fixed carrier `Token` is ordered by `Refines`; this fiber order
is witnessed by id-on-tokens morphisms. -/
theorem homOfRefines_id_iff {Token : Type} {R S : Family Token} :
    (∃ f : (⟨Token, R⟩ : TokenFamObj) ⟶ ⟨Token, S⟩, f.fn = id) ↔ Refines R S :=
  Proofs.Formats.Tokenization.Category.homOfRefines_id_iff

/-! ## Sequential composition of byte predicates -/

/-- `seqComp (· = []) Q = Q`: the empty-bytes predicate is a left identity. -/
@[simp] theorem seqComp_nil_left (Q : Bytes → Prop) : seqComp (· = []) Q = Q :=
  Proofs.Formats.Tokenization.Category.seqComp_nil_left Q

/-- `seqComp P (· = []) = P`: the empty-bytes predicate is a right identity. -/
@[simp] theorem seqComp_nil_right (P : Bytes → Prop) : seqComp P (· = []) = P :=
  Proofs.Formats.Tokenization.Category.seqComp_nil_right P

/-- `seqComp` is associative (via `List.append_assoc`). -/
theorem seqComp_assoc (P Q R : Bytes → Prop) :
    seqComp (seqComp P Q) R = seqComp P (seqComp Q R) :=
  Proofs.Formats.Tokenization.Category.seqComp_assoc P Q R

/-- `lift R []` is the identity of `seqComp`: it accepts only the empty bytestring.
Together with `lift_append_seqComp`, this expresses that `lift R` is a monoid
homomorphism from `(List Token, [], ++)` into the byte-language concatenation monoid
`(Bytes → Prop, (· = []), seqComp)`.  The residual-bytes form of the nil law is
`postfix_lift_nil` in the core library. -/
@[simp] theorem lift_nil_seqComp {Token : Type} (R : Family Token) :
    lift R [] = (· = []) :=
  Proofs.Formats.Tokenization.Category.lift_nil_seqComp R

/-- `lift R (w₁ ++ w₂)` decomposes as the `seqComp` of the two lifted parts.
This is the monoid-homomorphism law for concatenation; the residual-bytes form
is `postfix_lift_append` in the core library. -/
theorem lift_append_seqComp {Token : Type} (R : Family Token) (w₁ w₂ : List Token) :
    lift R (w₁ ++ w₂) = seqComp (lift R w₁) (lift R w₂) :=
  Proofs.Formats.Tokenization.Category.lift_append_seqComp R w₁ w₂

/-- For a literal encoder, `lift (graph enc) w` accepts exactly the concatenated
encoding `encodeList enc w`.  Graph compatibility in the `seqComp` language. -/
theorem lift_graph_seqComp {Token : Type} (enc : Token → Bytes) (w : List Token) :
    lift (graph enc) w = graph (encodeList enc) w :=
  Proofs.Formats.Tokenization.Category.lift_graph_seqComp enc w

end Silmaril.Formats.Tokenization
