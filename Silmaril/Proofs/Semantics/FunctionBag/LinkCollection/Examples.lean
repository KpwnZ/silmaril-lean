module

import Silmaril.Semantics.FunctionBag.LinkCollection.Thms

/-! A checked cross-owner link, collection comparisons and limits of the raw lattices. -/

namespace Silmaril.Semantics.FunctionBag.LinkCollection.Examples

private abbrev Program := PackedBag Unit Unit Nat String

private def callerId : FunctionId := ⟨0, 0⟩
private def calleeId : FunctionId := ⟨1, 0⟩
private def required : Import Unit Unit :=
  ⟨⟨"call", (callerId, 0), some calleeId⟩, "callee", (), []⟩
private def offered : Export Unit Unit :=
  ⟨⟨"entry", calleeId, some (callerId, 0)⟩, "callee", (), []⟩
private def binding : Binding Unit Unit := ⟨required, offered⟩

private def caller : Program :=
  ⟨⟨[callerId], [], [required], [], []⟩, ⟨fun _ => 10, ["caller gap"]⟩⟩
private def callee : Program :=
  ⟨⟨[calleeId], [], [], [offered], []⟩, ⟨fun _ => 20, ["callee gap"]⟩⟩

private def policy : LinkPolicy Unit Unit Nat where
  permits b := b.wire.caller.owner = 0
  placed base bindings := base = 16 ∧ bindings.length ≤ 1

private def witness : LinkWitness (caller.1.append callee.1) policy where
  bindings := [binding]
  placement := 16
  checked := by decide
  permits := by
    intro b hb
    rw [List.mem_singleton.mp hb]
    change binding.wire.caller.owner = 0
    decide
  placed := by
    change 16 = 16 ∧ [binding].length ≤ 1
    decide

private def closed : Program := ⟨witness.flatten, witness.flattenBag (appendBags caller.2 callee.2)⟩

private theorem closed_link : ((caller, callee), closed) ∈ binaryLink policy :=
  binaryLink_iff.mpr ⟨by decide, witness, rfl⟩

private theorem closes_cross_owner_call :
    ([caller, callee], closed) ∈ listLink (binaryLink policy) ∧
    closed.1.wires = [binding.wire] ∧ closed.1.imports = [] ∧ closed.1.exports = [] ∧
    closed.2.body ⟨callerId, by decide⟩ = 10 ∧ closed.2.body ⟨calleeId, by decide⟩ = 20 ∧
    closed.2.residual = ["caller gap", "callee gap"] :=
  ⟨(listFold_pair _ _ _).mpr closed_link, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The exact shape records the order of the combined inventory. -/
private theorem reverse_cannot_link : ((callee, caller), closed) ∉ binaryLink policy := by
  intro h
  obtain ⟨_, w, eq⟩ := binaryLink_iff.mp h
  have members := congrArg (fun p : Program => p.1.members) eq
  change [callerId, calleeId] = [calleeId, callerId] at members
  exact (by decide : [callerId, calleeId] ≠ [calleeId, callerId]) members

private theorem multiset_accepts_another_order :
    (([callee, caller] : List Program), closed) ∉ listLink (binaryLink policy) ∧
    ((↑([callee, caller] : List Program) : Multiset Program), closed) ∈ multisetLink (binaryLink policy) := by
  refine ⟨fun h => reverse_cannot_link ((listFold_pair _ _ _).mp h), ?_⟩
  exact ⟨[caller, callee], Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ []), closes_cross_owner_call.1⟩

/-- The unrestricted relation top includes an invalid sibling combination. -/
private theorem duplicate_owner_slot : ((caller, caller), caller) ∉ binaryLink policy :=
  fun h => (by decide : ¬ (caller.1.append caller.1).Valid) (binaryLink_iff.mp h).1

private def graph {A : Type} (f : A → A → A) : BinaryLink A :=
  (fun p : A × A => f p.1 p.2).graph

private theorem graph_assoc {A : Type} (f : A → A → A)
    (assoc : ∀ a b c, f (f a b) c = f a (f b c)) : Associative (graph f) := by
  intro a b c out
  change (∃ ab, f a b = ab ∧ f ab c = out) ↔ (∃ bc, f b c = bc ∧ f a bc = out)
  simp [← assoc]

private theorem graph_comm {A : Type} (f : A → A → A)
    (comm : ∀ a b, f a b = f b a) : Commutative (graph f) := by
  intro a b out
  change f a b = out ↔ f b a = out
  rw [comm a b]

/-- Natural addition descends to multisets and distinguishes repeated inputs. -/
private theorem addition_retains_multiplicity :
    ({n | n ∈ ([2, 3] : List Nat)}, 7) ∈ supportLink (graph Nat.add) ∧
    ((↑([2, 3] : List Nat) : Multiset Nat), 7) ∉ multisetLink (graph Nat.add) := by
  constructor
  · apply (supportLink_iff _ _).mpr
    refine ⟨[2, 2, 3], ?_, ⟨5, ⟨3, rfl, rfl⟩, rfl⟩⟩
    ext n
    simp
  · intro h
    have hList := (multisetLink_coe_iff (graph_assoc _ Nat.add_assoc)
      (graph_comm _ Nat.add_comm) [2, 3] 7).mp h
    have impossible : ((2, 3), 7) ∉ graph Nat.add := by
      change ¬ (2 + 3 = 7)
      decide
    exact impossible ((listFold_pair _ _ _).mp hList)

/-- Even a coherent support linker tests exact support, so inclusion of input
sets need not preserve a given outcome. -/
private theorem max_support_comparison :
    ({n | n ∈ ([2, 3, 2] : List Nat)}, 3) ∈ supportLink (graph Nat.max) ∧
    ({n | n ∈ ([2, 3, 2, 4] : List Nat)}, 3) ∉ supportLink (graph Nat.max) := by
  have assoc := graph_assoc Nat.max Nat.max_assoc
  have comm := graph_comm Nat.max Nat.max_comm
  have idem : Idempotent (graph Nat.max) := by
    intro a out
    change max a a = out ↔ out = a
    rw [max_self, eq_comm]
  refine ⟨(supportLink_setOf_iff assoc comm idem _ _).mpr ⟨3, ⟨2, rfl, rfl⟩, rfl⟩, ?_⟩
  intro h
  obtain ⟨tail, ⟨inner, ⟨last, rfl, hlast⟩, hinner⟩, htail⟩ :=
    (supportLink_setOf_iff assoc comm idem _ _).mp h
  change Nat.max 2 4 = inner at hlast
  subst inner
  change Nat.max 3 4 = tail at hinner
  subst tail
  exact (by decide : Nat.max 2 4 ≠ 3) htail

private def constantFalse : BinaryLink Bool := graph fun _ _ => false
private def xorLink : BinaryLink Bool := graph Bool.xor

private theorem join_loses_associativity :
    Associative constantFalse ∧ Associative xorLink ∧ ¬ Associative (constantFalse ⊔ xorLink) := by
  refine ⟨graph_assoc _ (by intros; rfl), graph_assoc _ (by decide), ?_⟩
  intro assoc
  have left : ∃ mid, ((false, true), mid) ∈ constantFalse ⊔ xorLink ∧
      ((mid, true), true) ∈ constantFalse ⊔ xorLink := ⟨false, Or.inl rfl, Or.inr rfl⟩
  obtain ⟨mid, hmid, htrue⟩ := (assoc false true true true).mp left
  cases mid with
  | false =>
    change false = true ∨ Bool.xor false false = true at htrue
    exact (by decide : ¬ (false = true ∨ Bool.xor false false = true)) htrue
  | true =>
    change false = true ∨ Bool.xor true true = true at hmid
    exact (by decide : ¬ (false = true ∨ Bool.xor true true = true)) hmid

/-- Each graph is single-valued. Their join admits two different outputs at one pair. -/
private theorem join_loses_single_valuedness :
    ∃ inp out₁ out₂, out₁ ≠ out₂ ∧ (inp, out₁) ∈ constantFalse ⊔ xorLink ∧
      (inp, out₂) ∈ constantFalse ⊔ xorLink :=
  ⟨(false, true), false, true, by decide, Or.inl rfl, Or.inr rfl⟩

end Silmaril.Semantics.FunctionBag.LinkCollection.Examples
