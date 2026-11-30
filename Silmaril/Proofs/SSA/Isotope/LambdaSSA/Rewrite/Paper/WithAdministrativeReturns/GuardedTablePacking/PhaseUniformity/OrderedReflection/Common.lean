module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedReflection.Execution

import Mathlib.Data.Fintype.Prod

/-! # Complete ordered observations determine the reachable paired table -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection

open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open TwoExitPoll (observe Result)
open ClosedTail.Example (exitRoute)

variable {K L : Nat} {d : NTable K} {e : NTable L}

private theorem word_cons {label label' query tag tag' pl pl' : Bool} {v v' : Word}
    (h : FreeMonoid.of (event label query (tag, pl)) * v =
      FreeMonoid.of (event label' query (tag', pl')) * v') :
    label = label' ∧ tag = tag' ∧ pl = pl' ∧ v = v' := by
  have lists := List.cons.inj (congrArg FreeMonoid.toList h)
  have head : label = label' ∧ tag = tag' ∧ pl = pl' := by simpa [event] using lists.1
  exact ⟨head.1, head.2.1, head.2.2, by simpa using congrArg FreeMonoid.ofList lists.2⟩

private theorem nonempty_of_access {i : Fin (K+1)} (h : ExitAccess d i) (q : Bool) :
    (observations false d i q).Nonempty := by
  induction h generalizing q with
  | @exit i tag h =>
    refine ⟨(.ok (result false), _), (unfold_observations d i q _ _).2 ⟨tag, false, 1, ?_, rfl⟩⟩
    rw [h]
    exact Set.mem_singleton _
  | @jump i j tag h _ ih =>
    obtain ⟨⟨r,v⟩, hv⟩ := ih false
    refine ⟨(r, _), (unfold_observations d i q _ _).2 ⟨tag, false, v, ?_, rfl⟩⟩
    rw [h]
    exact hv

private theorem one_ne_cons {l q tag pl : Bool} {v : Word}
    (eq : (1 : Word) = FreeMonoid.of (event l q (tag,pl)) * v) : False := by
  have lists := congrArg FreeMonoid.toList eq
  cases lists

private theorem no_empty_return {prefixes : Bool} {i : Fin (K+1)} {q : Bool} {r : Result}
    (h : (.ok r, 1) ∈ observations prefixes d i q) : False := by
  rcases (unfold_observationsWith prefixes d i q (.ok r) 1).1 h with
    ⟨_, bad, _⟩ | ⟨_, _, _, _, eq⟩
  · cases bad
  · exact one_ne_cons eq.symm

private theorem label_eq {i : Fin (K+1)} {j : Fin (L+1)} {q : Bool}
    (access : ExitAccess d i) (h : observations false d i q = observations false e j q) : d.label i = e.label j := by
  obtain ⟨⟨r,w⟩, hw⟩ := nonempty_of_access access q
  obtain ⟨_, _, _, _, hl⟩ := (unfold_observations d i q r w).1 hw
  obtain ⟨_, _, _, _, hr⟩ := (unfold_observations e j q r w).1 (h ▸ hw)
  exact (word_cons (hl.trans hr.symm)).1

/-- A completed exchange can be cancelled at a fixed row. -/
theorem prefix_exchange_iff {i : Fin (K+1)} (q tag pl : Bool) (r : Except Bool Result) (v : Word) :
    (r, FreeMonoid.of (event (d.label i) q (tag,pl)) * v) ∈ observations true d i q ↔
      (r,v) ∈ afterReply true d (d.branch i tag) pl := by
  rw [unfold_observationsWith]
  constructor
  · rintro (⟨_, _, eq⟩ | ⟨tag', pl', v', ht, eq⟩)
    · exact (one_ne_cons eq.symm).elim
    · obtain ⟨_, rfl, rfl, rfl⟩ := word_cons eq
      exact ht
  · intro h
    exact Or.inr ⟨tag, pl, v, h, rfl⟩

/-- An empty prefix reports exactly the pending first request. -/
theorem prefix_at_pending {i : Fin (K+1)} (q label : Bool) :
    (.error label, 1) ∈ observations true d i q ↔ label = d.label i := by
  rw [unfold_observationsWith]
  constructor
  · rintro (⟨_, eq, _⟩ | ⟨_, _, _, _, eq⟩)
    · exact Except.error.inj eq
    · exact (one_ne_cons eq.symm).elim
  · rintro rfl
    exact Or.inl ⟨rfl, rfl, rfl⟩

private theorem pending_label_eq {i : Fin (K+1)} {j : Fin (L+1)} {q : Bool}
    (h : observations true d i q = observations true e j q) : d.label i = e.label j :=
  (prefix_at_pending (d := e) q _).1 (h ▸ (prefix_at_pending (d := d) q _).2 rfl)

private theorem tail_subset {prefixes : Bool} {i : Fin (K+1)} {j : Fin (L+1)} {q : Bool}
    (h : observations prefixes d i q ⊆ observations prefixes e j q)
    (tag pl : Bool) : afterReply prefixes d (d.branch i tag) pl ⊆ afterReply prefixes e (e.branch j tag) pl := by
  rintro ⟨r,v⟩ hv
  have hw := h ((unfold_observationsWith prefixes d i q r _).2 (Or.inr ⟨tag, pl, v, hv, rfl⟩))
  rcases (unfold_observationsWith prefixes e j q r _).1 hw with
    ⟨_, _, eq⟩ | ⟨tag', pl', v', ht, eq⟩
  · exact (one_ne_cons eq.symm).elim
  · obtain ⟨_, rfl, rfl, rfl⟩ := word_cons eq
    exact ht

private theorem afterReply_eq {prefixes : Bool} {i : Fin (K+1)} {j : Fin (L+1)} {q : Bool}
    (h : observations prefixes d i q = observations prefixes e j q)
    (tag pl : Bool) : afterReply prefixes d (d.branch i tag) pl = afterReply prefixes e (e.branch j tag) pl :=
  Set.Subset.antisymm (tail_subset h.subset tag pl) (tail_subset h.symm.subset tag pl)

private inductive Matches (R : Fin (K+1) → Fin (L+1) → Prop) : NLeaf K → NLeaf L → Prop
  | exit : Matches R .exit .exit
  | jump {i j} : R i j → Matches R (.goto i) (.goto j)

private theorem matches_of_equal {prefixes : Bool} {i : Fin (K+1)} {j : Fin (L+1)} {q : Bool}
    (h : observations prefixes d i q = observations prefixes e j q)
    (tag : Bool) :
    Matches (fun i j => observations prefixes d i false = observations prefixes e j false) (d.branch i tag) (e.branch j tag) := by
  have tail := afterReply_eq h tag false
  cases hl : d.branch i tag <;> cases hr : e.branch j tag
  · exact .exit
  · rw [hl, hr] at tail
    have hm : (Except.ok (result false), 1) ∈ afterReply prefixes e _ false := tail.subset (Set.mem_singleton _)
    exact (no_empty_return hm).elim
  · rw [hl, hr] at tail
    have hm : (Except.ok (result false), 1) ∈ afterReply prefixes d _ false := tail.symm.subset (Set.mem_singleton _)
    exact (no_empty_return hm).elim
  · rw [hl, hr] at tail
    exact .jump tail

private inductive Paired (d : NTable K) (e : NTable L) : Fin (K+1) → Fin (L+1) → Prop
  | start : Paired d e d.start e.start
  | jump {i j i' j' tag} : Paired d e i j →
      d.branch i tag = .goto i' → e.branch j tag = .goto j' → Paired d e i' j'

private theorem pair_reachable {i j} (h : Paired d e i j) : d.Reachable i ∧ e.Reachable j := by
  induction h with
  | start => exact ⟨.entry, .entry⟩
  | jump _ hl hr ih => exact ⟨.jump ih.1 hl, .jump ih.2 hr⟩

private theorem pair_equal {prefixes : Bool}
    (entry : observations prefixes d d.start false = observations prefixes e e.start false)
    {i j} (h : Paired d e i j) :
    observations prefixes d i false = observations prefixes e j false := by
  induction h with
  | start => exact entry
  | @jump i j i' j' tag _ hl hr ih =>
    have m := matches_of_equal ih tag
    rw [hl, hr] at m
    cases m with
    | jump h => exact h

private theorem sim_image {M : Nat} {t : NTable M} {f : Fin (M+1) → Fin (K+1)}
    (sim : RowSimulation t d f) (all : ∀ p, t.Reachable p) (i : Fin (K+1)) :
    (∃ p, f p = i) ↔ d.Reachable i := by
  constructor
  · rintro ⟨p, rfl⟩
    induction all p with
    | entry => rw [sim.start]; exact .entry
    | @jump i j tag _ h ih =>
      have hb := sim.branch i tag
      rw [h] at hb
      exact .jump ih hb.symm
  · intro h
    induction h with
    | entry => exact ⟨t.start, sim.start⟩
    | @jump i j tag _ h ih =>
      obtain ⟨p, rfl⟩ := ih
      have hb := (sim.branch p tag).trans h
      cases hp : t.branch p tag with
      | exit => simp [hp, NLeaf.rename] at hb
      | goto p' =>
        rw [hp] at hb
        exact ⟨p', NLeaf.goto.inj hb⟩

private abbrev Pair (d : NTable K) (e : NTable L) :=
  {p : Fin (K+1) × Fin (L+1) // Paired d e p.1 p.2}

private theorem next_exists (p : Pair d e)
    (aligned : ∀ i j, Paired d e i j → ∀ tag, Matches (Paired d e) (d.branch i tag) (e.branch j tag))
    (tag : Bool) (i : Fin (K+1)) (h : d.branch p.val.1 tag = .goto i) :
    ∃ j, e.branch p.val.2 tag = .goto j := by
  have a := aligned _ _ p.property tag
  rw [h] at a
  cases hb : e.branch p.val.2 tag with
  | exit => rw [hb] at a; cases a
  | goto j => exact ⟨j, rfl⟩

open Classical in
private theorem common_of_observations {prefixes : Bool}
    (obsEntry : observations prefixes d d.start false = observations prefixes e e.start false)
    (readLabel : ∀ i j, d.Reachable i →
      observations prefixes d i false = observations prefixes e j false → d.label i = e.label j) :
    Nonempty (CommonReachable d e) := by
  have labels (p : Pair d e) : d.label p.val.1 = e.label p.val.2 :=
    readLabel _ _ (pair_reachable p.property).1 (pair_equal obsEntry p.property)
  have aligned (i j) (p : Paired d e i j) (tag : Bool) :
      Matches (Paired d e) (d.branch i tag) (e.branch j tag) := by
    have m := matches_of_equal (pair_equal obsEntry p) tag
    cases hl : d.branch i tag <;> cases hr : e.branch j tag <;> rw [hl, hr] at m <;> cases m
    · exact .exit
    · exact .jump (.jump p hl hr)
  let first : Pair d e := ⟨(d.start,e.start), .start⟩
  let : Nonempty (Pair d e) := ⟨first⟩
  let : Finite (Pair d e) := Finite.of_injective Subtype.val Subtype.val_injective
  let := Fintype.ofFinite (Pair d e)
  let n := Fintype.card (Pair d e) - 1
  have hn : Fintype.card (Pair d e) = n + 1 := by dsimp [n]; have := Fintype.card_pos (α := Pair d e); omega
  let idx : Pair d e ≃ Fin (n+1) := Fintype.equivFinOfCardEq hn
  let next (p : Pair d e) (tag : Bool) (i : Fin (K+1)) (h : d.branch p.val.1 tag = .goto i) :
      Pair d e :=
    let ex := next_exists p aligned tag i h
    ⟨(i, choose ex), .jump p.property h (choose_spec ex)⟩
  let branch (p : Pair d e) (tag : Bool) : NLeaf n :=
    match h : d.branch p.val.1 tag with
    | .exit => .exit
    | .goto i => .goto (idx (next p tag i h))
  let t : NTable n := ⟨fun i => d.label (idx.symm i).val.1, fun i => branch (idx.symm i), idx first⟩
  let lf (p : Fin (n+1)) : Fin (K+1) := (idx.symm p).val.1
  let rf (p : Fin (n+1)) : Fin (L+1) := (idx.symm p).val.2
  have left : RowSimulation t d lf := by
    refine ⟨by simp [t, lf, first], fun _ => rfl, ?_⟩
    intro p tag
    change (branch (idx.symm p) tag).rename lf = _
    unfold branch
    split <;> rename_i h <;> simp [lf, next, NLeaf.rename, h]
  have right : RowSimulation t e rf := by
    refine ⟨by simp [t, rf, first], fun p => labels (idx.symm p), ?_⟩
    intro p tag
    change (branch (idx.symm p) tag).rename rf = _
    unfold branch
    split
    · rename_i h
      have m := aligned _ _ (idx.symm p).property tag
      rw [h] at m
      cases he : e.branch (idx.symm p).val.2 tag with
      | exit => rfl
      | goto j => rw [he] at m; cases m
    · rename_i i h
      simpa [NLeaf.rename, rf, next] using (choose_spec (next_exists (idx.symm p) aligned tag i h)).symm
  have reached (p : Pair d e) : t.Reachable (idx p) := by
    rcases p with ⟨⟨i,j⟩,h⟩
    change Paired d e i j at h
    induction h with
    | start => exact .entry
    | @jump i j i' j' tag previous hl hr ih =>
      refine .jump (tag := tag) ih ?_
      change branch (idx.symm (idx ⟨(i,j), previous⟩)) tag = _
      rw [idx.symm_apply_apply]
      unfold branch
      split
      · rename_i he
        rw [hl] at he
        cases he
      · rename_i k hk
        have ek := NLeaf.goto.inj (hk.symm.trans hl)
        subst k
        congr 2
        apply Subtype.ext
        exact Prod.ext rfl (NLeaf.goto.inj ((choose_spec (next_exists ⟨(i,j), previous⟩ aligned tag i' hl)).symm.trans hr))
  have all (p) : t.Reachable p := by simpa using reached (idx.symm p)
  exact ⟨⟨n, t, lf, rf, left, right, all, sim_image left all, sim_image right all⟩⟩

theorem common_of_trace_eq_proof
    (entry : ∀ q, observe (d.withExit exitRoute) q = observe (e.withExit exitRoute) q)
    (access : ∀ i, d.Reachable i → ExitAccess d i) :
    Nonempty (CommonReachable d e) := by
  apply common_of_observations (prefixes := false)
  · rw [← entry_observations, ← entry_observations, entry false]
  · intro i j hi same
    exact label_eq (access i hi) same

theorem common_of_prefix_eq_proof
    (entry : prefixObserve (d.withExit exitRoute) false = prefixObserve (e.withExit exitRoute) false) :
    Nonempty (CommonReachable d e) := by
  apply common_of_observations (prefixes := true)
  · rw [← entry_observationsWith, ← entry_observationsWith]
    exact congrArg _ entry
  · exact fun _ _ _ => pending_label_eq

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.OrderedReflection
