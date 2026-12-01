module

public import Silmaril.Formats.Tokenization.Category.Defs

public section

namespace Silmaril.Proofs.Formats.Tokenization.Category

open Silmaril.Formats.Tokenization CategoryTheory

/-! ## Preorder / partial order -/

theorem familyPartialOrder_antisymm {Token : Type} {R S : Family Token}
    (hRS : Refines R S) (hSR : Refines S R) : R = S :=
  refines_antisymm hRS hSR

theorem le_meet_iff {Token : Type} {R S T : Family Token} :
    T ≤ meet R S ↔ T ≤ R ∧ T ≤ S :=
  refines_meet_iff

theorem join_le_iff {Token : Type} {R S T : Family Token} :
    join R S ≤ T ↔ R ≤ T ∧ S ≤ T :=
  join_refines_iff

/-! ## `listLiftFunctor` faithfulness -/

instance listLiftFunctor_faithful : Functor.Faithful listLiftFunctor where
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
      ⟨List Token, graph (encodeList encode)⟩ :=
  congrArg (TokenFamObj.mk (List Token)) (lift_graph encode)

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
    (∃ f : (⟨Token, R⟩ : TokenFamObj) ⟶ ⟨Token, S⟩, f.fn = id) ↔ Refines R S := by
  constructor
  · rintro ⟨f, hf⟩ t bs ht
    have h := f.preserves ht
    rw [hf] at h
    exact h
  · exact fun h => ⟨TokenFamObj.homOfRefines h, rfl⟩

/-! ## Sequential composition of byte predicates -/

@[simp] theorem seqComp_nil_left (Q : Bytes → Prop) : seqComp (· = []) Q = Q := by
  funext bs; apply propext
  show (∃ l r, l = [] ∧ Q r ∧ bs = l ++ r) ↔ Q bs
  constructor
  · rintro ⟨l, r, rfl, hQ, rfl⟩; simpa
  · intro h; exact ⟨[], bs, rfl, h, by simp⟩

@[simp] theorem seqComp_nil_right (P : Bytes → Prop) : seqComp P (· = []) = P := by
  funext bs; apply propext
  show (∃ l r, P l ∧ r = [] ∧ bs = l ++ r) ↔ P bs
  constructor
  · rintro ⟨l, r, hP, rfl, rfl⟩; simpa
  · intro h; exact ⟨bs, [], h, rfl, by simp⟩

theorem seqComp_assoc (P Q R : Bytes → Prop) :
    seqComp (seqComp P Q) R = seqComp P (seqComp Q R) := by
  funext bs; apply propext
  show (∃ lr r, (∃ l m, P l ∧ Q m ∧ lr = l ++ m) ∧ R r ∧ bs = lr ++ r) ↔
       (∃ l qr, P l ∧ (∃ q r, Q q ∧ R r ∧ qr = q ++ r) ∧ bs = l ++ qr)
  constructor
  · rintro ⟨lr, r, ⟨l, m, hP, hQ, rfl⟩, hR, rfl⟩
    exact ⟨l, m ++ r, hP, ⟨m, r, hQ, hR, rfl⟩, List.append_assoc l m r⟩
  · rintro ⟨l, qr, hP, ⟨q, r, hQ, hR, rfl⟩, rfl⟩
    exact ⟨l ++ q, r, ⟨l, q, hP, hQ, rfl⟩, hR, (List.append_assoc l q r).symm⟩

/-- `lift R []` is the identity of `seqComp`: it accepts only the empty bytestring. -/
@[simp] theorem lift_nil_seqComp {Token : Type} (R : Family Token) :
    lift R [] = (· = []) := by
  funext bs; apply propext; exact lift_nil

/-- `lift R (w₁ ++ w₂)` decomposes as the sequential composition of the two parts. -/
theorem lift_append_seqComp {Token : Type} (R : Family Token) (w₁ w₂ : List Token) :
    lift R (w₁ ++ w₂) = seqComp (lift R w₁) (lift R w₂) := by
  funext bs; apply propext
  show lift R (w₁ ++ w₂) bs ↔ ∃ l r, lift R w₁ l ∧ lift R w₂ r ∧ bs = l ++ r
  exact lift_append

/-- For a literal encoder, `lift (graph enc) w` accepts exactly `encodeList enc w`. -/
theorem lift_graph_seqComp {Token : Type} (enc : Token → Bytes) (w : List Token) :
    lift (graph enc) w = graph (encodeList enc) w :=
  congrFun (lift_graph enc) w

end Silmaril.Proofs.Formats.Tokenization.Category
