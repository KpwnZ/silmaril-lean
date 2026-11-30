module

public import Mathlib.Data.List.Dedup
public import Silmaril.Semantics.FunctionBag.LinkCollection.Defs
public import Silmaril.Semantics.FunctionBag.Thms
import Silmaril.Proofs.Semantics.FunctionBag.LinkCollection.Basic

@[expose] public section
namespace Silmaril.Semantics.FunctionBag.LinkCollection

universe u
variable {A : Type u} {link : BinaryLink A}

/-- The raw binary and collection relation spaces are powersets. -/
theorem relation_lattices (A : Type u) :
    Nonempty (CompleteLattice (BinaryLink A) × CompleteLattice (SetRel (List A) A) ×
      CompleteLattice (SetRel (Multiset A) A) × CompleteLattice (SetRel (Set A) A)) :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩⟩

theorem listFold_pair (a b out : A) : ([a, b], out) ∈ listLink link ↔ ((a, b), out) ∈ link := by
  change out ∈ listFold link [a, b] ↔ _
  simp [listFold]

/-- Enlarging the binary relation can only admit additional schedules and outcomes. -/
theorem listLink_mono : Monotone (listLink (A := A)) :=
  fun _ _ h p hp => Proofs.listFold_mono p.1 h hp

theorem multisetLink_mono : Monotone (multisetLink (A := A)) :=
  fun _ _ h _ ⟨xs, eq, hx⟩ => ⟨xs, eq, listLink_mono h hx⟩

theorem supportLink_mono : Monotone (supportLink (A := A)) :=
  fun _ _ h _ ⟨bag, eq, hb⟩ => ⟨bag, eq, multisetLink_mono h hb⟩

/-- Every permutation gives exactly the same outcomes under relational
associativity and commutativity. -/
theorem listFold_perm (assoc : Associative link) (comm : Commutative link)
    {xs ys : List A} (perm : xs.Perm ys) : listFold link xs = listFold link ys :=
  Proofs.listFold_perm assoc comm perm

/-- Coherence for every permutation is equivalent to the two binary laws. -/
theorem listFold_perm_iff :
    (∀ {xs ys : List A}, xs.Perm ys → listFold link xs = listFold link ys) ↔
      Associative link ∧ Commutative link := Proofs.listFold_perm_iff

theorem multisetLink_of_list {xs : List A} {out : A} (h : (xs, out) ∈ listLink link) :
    ((xs : Multiset A), out) ∈ multisetLink link := ⟨xs, rfl, h⟩

theorem multisetLink_coe_iff (assoc : Associative link) (comm : Commutative link)
    (xs : List A) (out : A) : ((xs : Multiset A), out) ∈ multisetLink link ↔
      (xs, out) ∈ listLink link := Proofs.multisetLink_coe_iff assoc comm xs out

/-- Deduplication uses relational idempotence in addition to the permutation laws. -/
theorem listFold_dedup [DecidableEq A] (assoc : Associative link) (comm : Commutative link)
    (idem : Idempotent link) (xs : List A) : listFold link xs.dedup = listFold link xs :=
  Proofs.listFold_dedup assoc comm idem xs

theorem listFold_same_support (assoc : Associative link) (comm : Commutative link)
    (idem : Idempotent link) {xs ys : List A} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    listFold link xs = listFold link ys := Proofs.listFold_same_support assoc comm idem same

/-- Coherence for every pair of lists of the same support adds exactly idempotence. -/
theorem listFold_support_iff :
    (∀ {xs ys : List A}, (∀ a, a ∈ xs ↔ a ∈ ys) → listFold link xs = listFold link ys) ↔
      Associative link ∧ Commutative link ∧ Idempotent link := Proofs.listFold_support_iff

/-- Without algebraic premises, support linking is the existential image of
list linking under the map that forgets order and multiplicity. -/
theorem supportLink_iff (support : Set A) (out : A) : (support, out) ∈ supportLink link ↔
    ∃ xs : List A, {a | a ∈ xs} = support ∧ (xs, out) ∈ listLink link :=
  Proofs.supportLink_iff support out

theorem supportLink_setOf_iff (assoc : Associative link) (comm : Commutative link)
    (idem : Idempotent link) (xs : List A) (out : A) :
    ({a | a ∈ xs}, out) ∈ supportLink link ↔ (xs, out) ∈ listLink link :=
  Proofs.supportLink_setOf_iff assoc comm idem xs out

theorem supportLink_multiset_iff (assoc : Associative link) (comm : Commutative link)
    (idem : Idempotent link) (bag : Multiset A) (out : A) :
    ({a | a ∈ bag}, out) ∈ supportLink link ↔ (bag, out) ∈ multisetLink link :=
  Proofs.supportLink_multiset_iff assoc comm idem bag out

section FunctionBag

variable {ABI Effect Place Body Residual : Type} [DecidableEq ABI] [DecidableEq Effect]
variable {policy : LinkPolicy ABI Effect Place}
variable {left right out : PackedBag ABI Effect Body Residual}

/-- Witness proposals form a pointwise powerset. The admissible output relations
form an interval with the entire witnessed graph as top. -/
theorem functionBag_lattices (policy : LinkPolicy ABI Effect Place) (Body Residual : Type) :
    Nonempty (CompleteLattice (Proposals policy Body Residual) ×
      CompleteLattice (AdmissibleLinks policy Body Residual)) := ⟨⟨inferInstance, inferInstance⟩⟩

theorem binaryLinkOf_mono : Monotone (binaryLinkOf (policy := policy) (Body := Body) (Residual := Residual)) :=
  fun _ _ h p ⟨valid, w, hw, eq⟩ => ⟨valid, w, h p.1.1 p.1.2 hw, eq⟩

theorem binaryLinkOf_le (proposals : Proposals policy Body Residual) :
    binaryLinkOf proposals ≤ binaryLink policy := binaryLinkOf_mono le_top

/-- Exactly the outputs of flattening a landed witness at a valid combined cut. -/
theorem binaryLink_iff : ((left, right), out) ∈ binaryLink policy ↔
    (left.1.append right.1).Valid ∧ ∃ w : LinkWitness (left.1.append right.1) policy,
      out = ⟨w.flatten, w.flattenBag (appendBags left.2 right.2)⟩ :=
  ⟨fun ⟨valid, w, _, eq⟩ => ⟨valid, w, eq⟩,
    fun ⟨valid, w, eq⟩ => ⟨valid, w, Set.mem_univ _, eq⟩⟩

theorem binaryLink_output_valid (h : ((left, right), out) ∈ binaryLink policy) : out.1.Valid := by
  obtain ⟨valid, w, rfl⟩ := binaryLink_iff.mp h
  exact w.flatten_valid valid

end FunctionBag
end Silmaril.Semantics.FunctionBag.LinkCollection
