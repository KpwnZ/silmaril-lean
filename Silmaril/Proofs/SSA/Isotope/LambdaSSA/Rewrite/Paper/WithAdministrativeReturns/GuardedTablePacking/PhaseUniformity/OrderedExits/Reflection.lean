module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedExits.Execution
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedExits.Replay
import Mathlib.Data.Fintype.Prod

/-! # Pending requests and ordered returns recover the row relation -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits

open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open TwoExitPoll (Result)
open NTable.OrderedReflection (prefixObserve)

variable {K L M m : Nat} {s : Table K m} {t : Table L m}

private theorem one_ne_cons {l q tag pl : Bool} {v : Word}
    (eq : (1 : Word) = FreeMonoid.of (event l q (tag,pl)) * v) : False := by
  have lists := congrArg FreeMonoid.toList eq
  cases lists

private theorem word_cons {label label' q tag tag' pl pl' : Bool} {v v' : Word}
    (h : FreeMonoid.of (event label q (tag, pl)) * v =
      FreeMonoid.of (event label' q (tag', pl')) * v') :
    tag = tag' ∧ pl = pl' ∧ v = v' := by
  have lists := List.cons.inj (congrArg FreeMonoid.toList h)
  have head : label = label' ∧ tag = tag' ∧ pl = pl' := by simpa [event] using lists.1
  exact ⟨head.2.1, head.2.2, by simpa using congrArg FreeMonoid.ofList lists.2⟩

theorem exchange_iff {i : Fin (K+1)} (q tag pl : Bool) (r : Except Bool Result) (v : Word) :
    (r, FreeMonoid.of (event (s.label i) q (tag,pl)) * v) ∈ observations s i q ↔
      (r,v) ∈ after s (s.branch i tag) pl := by
  rw [unfold_observations]
  constructor
  · rintro (⟨_, eq⟩ | ⟨tag', pl', v', h, eq⟩)
    · exact (one_ne_cons eq.symm).elim
    · obtain ⟨rfl, rfl, rfl⟩ := word_cons eq
      exact h
  · intro h
    exact Or.inr ⟨tag, pl, v, h, rfl⟩

private theorem opcode_eq {i : Fin (K+1)} {j : Fin (L+1)} {q : Bool}
    (h : observations s i q = observations t j q) : s.label i = t.label j := by
  have pending := (unfold_observations s i q (.error (s.label i)) 1).2 (Or.inl ⟨rfl,rfl⟩)
  rw [h] at pending
  rcases (unfold_observations t j q _ _).1 pending with ⟨e, _⟩ | ⟨_, _, _, _, e⟩
  · exact Except.error.inj e
  · exact (one_ne_cons e.symm).elim

private theorem no_empty_return {i : Fin (K+1)} {q : Bool} {r : Result}
    (h : (.ok r, 1) ∈ observations s i q) : False := by
  rcases (unfold_observations s i q (.ok r) 1).1 h with ⟨bad, _⟩ | ⟨_, _, _, _, eq⟩
  · cases bad
  · exact one_ne_cons eq.symm

private theorem tail_subset {i : Fin (K+1)} {j : Fin (L+1)} {q : Bool}
    (h : observations s i q ⊆ observations t j q) (tag pl : Bool) :
    after s (s.branch i tag) pl ⊆ after t (t.branch j tag) pl := by
  rintro ⟨r,v⟩ hv
  have hw := h ((unfold_observations s i q r _).2 (Or.inr ⟨tag, pl, v, hv, rfl⟩))
  rcases (unfold_observations t j q r _).1 hw with ⟨_, eq⟩ | ⟨tag', pl', v', ht, eq⟩
  · exact (one_ne_cons eq.symm).elim
  · obtain ⟨rfl, rfl, rfl⟩ := word_cons eq
    exact ht

private theorem branches_match {i : Fin (K+1)} {j : Fin (L+1)} {q : Bool}
    (h : observations s i q = observations t j q) (tag : Bool) :
    Leaf.Matches (fun a b => observations s a false = observations t b false) (s.branch i tag) (t.branch j tag) := by
  have eq := Set.Subset.antisymm (tail_subset h.subset tag false) (tail_subset h.symm.subset tag false)
  cases hl : s.branch i tag <;> cases hr : t.branch j tag
  · rw [hl, hr] at eq
    exact .jump eq
  · rw [hl, hr] at eq
    have hm : (Except.ok (returned _ false), 1) ∈ after s _ false := eq.symm.subset (Set.mem_singleton _)
    exact (no_empty_return hm).elim
  · rw [hl, hr] at eq
    have hm : (Except.ok (returned _ false), 1) ∈ after t _ false := eq.subset (Set.mem_singleton _)
    exact (no_empty_return hm).elim
  · rename_i a b
    rw [hl, hr] at eq
    have hm : (Except.ok (returned a false), (1 : Word)) ∈ {(Except.ok (returned b false), (1 : Word))} :=
      eq.subset (Set.mem_singleton _)
    have resultEq := Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.1 hm)).1
    have indexEq : a = b := Fin.ext (congrArg Prod.fst resultEq)
    subst b
    exact .exit a

theorem of_prefix_proof (entry : prefixObserve s.source false = prefixObserve t.source false) :
    ∃ R, Bisimulation s t R := by
  refine ⟨(fun a b => observations s a false = observations t b false), ?_, ?_, ?_⟩
  · rw [← entry_observations_proof, ← entry_observations_proof, entry]
  · exact fun _ _ => opcode_eq
  · exact fun _ _ => branches_match

private theorem matching_exit_index {R : Fin (K+1) → Fin (L+1) → Prop} {a b : Fin m}
    (h : Leaf.Matches R (.exit a) (.exit b)) : a = b := by cases h; rfl

private theorem matching_next {R : Fin (K+1) → Fin (L+1) → Prop} {a b}
    (h : Leaf.Matches (m := m) R (.jump a) (.jump b)) : R a b := by cases h; assumption

private noncomputable def joinLeaf {R : Fin (K+1) → Fin (L+1) → Prop}
    (idx : {p : Fin (K+1) × Fin (L+1) // R p.1 p.2} ≃ Fin (M+1))
    (a : Leaf K m) (b : Leaf L m) (h : Leaf.Matches R a b) : Leaf M m :=
  match a,b with
  | .exit i, _ => .exit i
  | .jump i, .jump j => .jump (idx ⟨(i,j), matching_next h⟩)
  | .jump _, .exit _ => False.elim (by cases h)

private theorem joined_left {R : Fin (K+1) → Fin (L+1) → Prop}
    (idx : {p : Fin (K+1) × Fin (L+1) // R p.1 p.2} ≃ Fin (M+1))
    (a : Leaf K m) (b : Leaf L m) (h : Leaf.Matches R a b) :
    (joinLeaf idx a b h).map (fun i => (idx.symm i).val.1) = a := by
  cases a <;> cases b
  · simp [joinLeaf, Leaf.map]
  · cases h
  · cases h
  · rfl

private theorem joined_right {R : Fin (K+1) → Fin (L+1) → Prop}
    (idx : {p : Fin (K+1) × Fin (L+1) // R p.1 p.2} ≃ Fin (M+1))
    (a : Leaf K m) (b : Leaf L m) (h : Leaf.Matches R a b) :
    (joinLeaf idx a b h).map (fun i => (idx.symm i).val.2) = b := by
  cases a <;> cases b
  · simp [joinLeaf, Leaf.map]
  · cases h
  · cases h
  · exact congrArg Leaf.exit (matching_exit_index h)

theorem bisim_replay_proof {R} (h : Bisimulation s t R) :
    WithPhaseUniformity.Eqv false [_root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload.Bit]
      s.source t.source (Bits m) := by
  classical
  let Row := {p : Fin (K+1) × Fin (L+1) // R p.1 p.2}
  let first : Row := ⟨(s.start,t.start), h.start⟩
  let : Nonempty Row := ⟨first⟩
  let : Finite Row := Finite.of_injective Subtype.val Subtype.val_injective
  let := Fintype.ofFinite Row
  let n := Fintype.card Row - 1
  have hn : Fintype.card Row = n + 1 := by
    dsimp [n]
    have := Fintype.card_pos (α := Row)
    omega
  let idx : Row ≃ Fin (n+1) := Fintype.equivFinOfCardEq hn
  let f (i : Fin (n+1)) := (idx.symm i).val.1
  let g (i : Fin (n+1)) := (idx.symm i).val.2
  let u : Table n m := ⟨idx first, fun i => s.label (f i), fun i tag =>
    joinLeaf idx (s.branch (f i) tag) (t.branch (g i) tag) (h.branch _ _ (idx.symm i).property tag)⟩
  have left : RowMap u s f :=
    ⟨by simp [u, f, first], fun _ => rfl, fun _ _ => joined_left idx _ _ _⟩
  have right : RowMap u t g :=
    ⟨by simp [u, g, first], fun i => h.opcode _ _ (idx.symm i).property, fun _ _ => joined_right idx _ _ _⟩
  exact (map_replay_proof left).symm.trans (map_replay_proof right)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits
