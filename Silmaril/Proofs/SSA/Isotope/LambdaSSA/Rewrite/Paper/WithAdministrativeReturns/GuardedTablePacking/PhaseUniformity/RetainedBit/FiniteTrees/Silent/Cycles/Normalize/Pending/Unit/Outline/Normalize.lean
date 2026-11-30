module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Replay
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Trim.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Normalize.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K N m : Nat}

private theorem in_subtree (rows : Fin (N+1) → Plan N m) (root : Plan N m) {p : Plan N m}
    (hp : p ∈ root.requests) : p.requests ⊆ root.requests ∧ (Safe rows root → Safe rows p) := by
  induction root with
  | stop a => simp [Plan.requests] at hp
  | ask op q a b c d ha hb hc hd =>
    simp only [Plan.requests, List.mem_cons, List.mem_append, or_assoc] at hp
    rcases hp with rfl | pa | pb | pc | pd
    · exact ⟨fun _ h => h,id⟩
    · exact ⟨fun s hs => by simp [Plan.requests, (ha pa).1 hs], fun h => (ha pa).2 h.1⟩
    · exact ⟨fun s hs => by simp [Plan.requests, (hb pb).1 hs], fun h => (hb pb).2 h.2.1⟩
    · exact ⟨fun s hs => by simp [Plan.requests, (hc pc).1 hs], fun h => (hc pc).2 h.2.2.1⟩
    · exact ⟨fun s hs => by simp [Plan.requests, (hd pd).1 hs], fun h => (hd pd).2 h.2.2.2⟩

private theorem in_proper (rows : Fin (N+1) → Plan N m) {root p : Plan N m}
    (hp : p ∈ properRequests root) :
    p.requests ⊆ properRequests root ∧ (Safe rows root → Safe rows p) := by
  cases root with
  | stop a => simp [properRequests] at hp
  | ask op q a b c d =>
    simp only [properRequests, List.mem_append, or_assoc] at hp
    rcases hp with pa | pb | pc | pd
    · have h := in_subtree rows a pa
      exact ⟨fun s hs => by simp [properRequests, h.1 hs], fun safe => h.2 safe.1⟩
    · have h := in_subtree rows b pb
      exact ⟨fun s hs => by simp [properRequests, h.1 hs], fun safe => h.2 safe.2.1⟩
    · have h := in_subtree rows c pc
      exact ⟨fun s hs => by simp [properRequests, h.1 hs], fun safe => h.2 safe.2.2.1⟩
    · have h := in_subtree rows d pd
      exact ⟨fun s hs => by simp [properRequests, h.1 hs], fun safe => h.2 safe.2.2.2⟩

private theorem worker_safe (rows : Fin (N+1) → Plan N m) (safe : ∀ i, Safe rows (rows i))
    (i : Fin (workerCount rows+1)) :
    Safe rows (worker rows i) ∧ properRequests (worker rows i) ⊆ requests rows := by
  induction i using Fin.cases with
  | zero => exact ⟨.inl rfl, List.nil_subset _⟩
  | succ j =>
    have mem : worker rows j.succ ∈ requests rows := List.get_mem _ j
    obtain ⟨root, hin, hp⟩ := List.mem_flatMap.1 mem
    obtain ⟨k,rfl⟩ := List.mem_ofFn.1 hin
    obtain ⟨subset, inherits⟩ := in_proper rows hp
    refine ⟨inherits (safe k), fun p h => proper_in_requests rows k (subset ?_)⟩
    cases hplan : worker rows j.succ with
    | stop a => simp [properRequests, hplan] at h
    | ask op q a b c d =>
      rw [hplan] at h
      exact List.mem_cons_of_mem _ h

private theorem row_safe (rows : Fin (N+1) → Plan N m) (safe : ∀ i, Safe rows (rows i))
    (j : Fin (size rows+1)) :
    Safe rows (atRow rows j) ∧ properRequests (atRow rows j) ⊆ requests rows := by
  induction j using Fin.addCases (m := N+1) (n := workerCount rows+1) with
  | left i =>
    change Safe rows (atRow rows (baseTag rows i)) ∧ properRequests (atRow rows (baseTag rows i)) ⊆ requests rows
    rw [at_base]
    exact ⟨safe i, proper_in_requests rows i⟩
  | right i =>
    change Safe rows (atRow rows (workerTag rows i)) ∧ properRequests (atRow rows (workerTag rows i)) ⊆ requests rows
    rw [at_worker]
    exact worker_safe rows safe i

private theorem base_zero (rows : Fin (N+1) → Plan N m) : baseTag rows 0 = 0 := rfl

private theorem base_request (rows : Fin (N+1) → Plan N m) {j : Fin (N+1)}
    (h : j = 0 ∨ ∃ op q a b c d, rows j = .ask op q a b c d) :
    Target (flat rows) (.jump (baseTag rows j)) := by
  rcases h with rfl | ⟨op,q,a,b,c,d,eq⟩
  · exact .inl (base_zero rows)
  · right
    refine ⟨op,q,fun tag pl => route rows (arm tag pl a b c d),?_⟩
    rw [flat, at_base, eq]
    rfl

private theorem route_target (rows : Fin (N+1) → Plan N m) (p : Plan N m) (good : Safe rows p)
    (available : p.requests ⊆ requests rows) : Target (flat rows) (route rows p) := by
  cases p with
  | stop a =>
    cases a with
    | exit e b => exact trivial
    | jump j b => exact base_request rows good
  | ask op q a b c d =>
    have mem : Plan.ask op q a b c d ∈ requests rows := available (by simp [Plan.requests])
    right
    refine ⟨op,q,fun tag pl => route rows (arm tag pl a b c d),?_⟩
    rw [flat, at_worker, worker_at rows _ mem]
    rfl

private theorem flat_closed (rows : Fin (N+1) → Plan N m) (safe : ∀ i, Safe rows (rows i))
    {j : Fin (size rows+1)} {op q : Bool} {next : Bool → Bool → ResidualAction (size rows) m}
    (req : flat rows j = .request op q next) (tag pl : Bool) :
    Target (flat rows) (next tag pl) := by
  obtain ⟨good, available⟩ := row_safe rows safe j
  unfold flat at req
  cases he : atRow rows j with
  | stop a => rw [he, flatRow] at req; cases req
  | ask op' q' a b c d =>
    rw [he, flatRow] at req
    cases req
    rw [he] at good available
    cases tag <;> cases pl <;> apply route_target
    · exact good.1
    · intro p hp; exact available (by simpa only [properRequests, List.mem_append, or_assoc] using (Or.inl hp :
        p ∈ a.requests ∨ p ∈ b.requests ∨ p ∈ c.requests ∨ p ∈ d.requests))
    · exact good.2.1
    · intro p hp; exact available (by simpa only [properRequests, List.mem_append, or_assoc] using (Or.inr (.inl hp) :
        p ∈ a.requests ∨ p ∈ b.requests ∨ p ∈ c.requests ∨ p ∈ d.requests))
    · exact good.2.2.1
    · intro p hp; exact available (by simpa only [properRequests, List.mem_append, or_assoc] using (Or.inr (.inr (.inl hp)) :
        p ∈ a.requests ∨ p ∈ b.requests ∨ p ∈ c.requests ∨ p ∈ d.requests))
    · exact good.2.2.2
    · intro p hp; exact available (by simpa only [properRequests, List.mem_append, or_assoc] using (Or.inr (.inr (.inr hp)) :
        p ∈ a.requests ∨ p ∈ b.requests ∨ p ∈ c.requests ∨ p ∈ d.requests))

private theorem flat_selector_target (rows : Fin (N+1) → Plan N m) {a : ResidualAction N m}
    (entry : Safe rows (.stop (ResidualAction.toTransfer a))) :
    Target (flat rows) (a.map (baseTag rows)) := by
  cases a with
  | exit e b => exact trivial
  | jump j => exact base_request rows entry

theorem compact_select_map_proof (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m) (b : Bool)
    (entry : Safe rows (.stop (ResidualAction.toTransfer (a b)))) :
    ((compact rows a).select b).map (Trim.place (flat rows)) = (a b).map (baseTag rows) :=
  Trim.lift_map (flat_selector_target rows entry)

theorem safe_compact_proof (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m)
    (spin : rows 0 = spinPlan N m) (safe : ∀ j, Safe rows (rows j))
    (entry : ∀ b, Safe rows (.stop (ResidualAction.toTransfer (a b)))) :
    WithPhaseUniformity.Eqv false [Bit] (selectedUnitCFG rows a)
      (compact rows a).enter (Bits m) := by
  have zero : flat rows 0 = .terminal (.jump 0) := by
    conv_lhs => rw [← base_zero rows]
    rw [flat, at_base, spin]
    rfl
  exact (WithPhaseUniformity.ofTablePacking false (outline_proof rows a)).trans
    (Trim.replay (flat rows) (fun b => (a b).map (baseTag rows)) zero
      (fun b => flat_selector_target rows (entry b))
      (fun _ _ _ _ row tag pl => flat_closed rows safe row tag pl))

theorem safe_outline_proof (rows : Fin (N+1) → Plan N m) (a : Bool → ResidualAction N m)
    (spin : rows 0 = spinPlan N m) (safe : ∀ j, Safe rows (rows j))
    (entry : ∀ b, Safe rows (.stop (ResidualAction.toTransfer (a b)))) :
    ∃ (k : Nat) (g : UnitTable k m) (b : Bool → ResidualAction k m),
      WithPhaseUniformity.Eqv false [Bit] (selectedUnitCFG rows a) (g.enter b) (Bits m) :=
  ⟨_,_,_,safe_compact_proof rows a spin safe entry⟩

private theorem safe_redirect {rows : Fin (N+1) → Plan N m} (h : RankedHops rows) (p : Plan N m) :
    Safe h.normalRows (mapPlan h.redirect p) := by
  induction p with
  | stop a =>
    cases a with
    | exit e b => exact trivial
    | jump j b =>
      simp only [mapPlan, RankedHops.redirect]
      cases e : h.resolve j with
      | exit e b => exact trivial
      | jump k => exact h.resolve_jump e
  | ask op q a b c d ha hb hc hd => exact ⟨ha,hb,hc,hd⟩

theorem ranked_compact_proof {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    (entry : Bool → Fin (N+1)) :
    WithPhaseUniformity.Eqv false [Bit] (h.normalized entry)
      (compact h.normalRows (h.resolve ∘ entry)).enter (Bits m) := by
  refine safe_compact_proof h.normalRows (h.resolve ∘ entry) h.normalRows_spin
    (fun j => safe_redirect h (rows j)) ?_
  intro b
  change Safe h.normalRows (.stop (ResidualAction.toTransfer (h.resolve (entry b))))
  cases e : h.resolve (entry b) with
  | exit i v => exact trivial
  | jump j => exact h.resolve_jump e

theorem ranked_outline_proof {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    (entry : Bool → Fin (N+1)) :
    ∃ (k : Nat) (g : UnitTable k m) (a : Bool → ResidualAction k m),
      WithPhaseUniformity.Eqv false [Bit] (h.normalized entry) (g.enter a) (Bits m) :=
  ⟨_,_,_,ranked_compact_proof h entry⟩

theorem compile_replay_proof (t : Table K m) (i : Fin (K+1)) :
    WithPhaseUniformity.Eqv false [Bit] (t.enter i)
      (compile t i).enter (Bits m) := by
  refine (t.computedNormalized_replay i).trans ?_
  simpa only [RankedHops.normalized, Function.comp_def, t.computedRows_agree,
    t.computedAction_agrees, Table.computedNormalized, compile] using
    ranked_compact_proof t.computedHops (fun b => t.computedClosed.index (i,b))

theorem original_outline_proof (t : Table K m) (i : Fin (K+1)) :
    ∃ (k : Nat) (g : UnitTable k m) (a : Bool → ResidualAction k m),
      WithPhaseUniformity.Eqv false [Bit] (t.enter i) (g.enter a) (Bits m) :=
  ⟨_,_,_,compile_replay_proof t i⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline
