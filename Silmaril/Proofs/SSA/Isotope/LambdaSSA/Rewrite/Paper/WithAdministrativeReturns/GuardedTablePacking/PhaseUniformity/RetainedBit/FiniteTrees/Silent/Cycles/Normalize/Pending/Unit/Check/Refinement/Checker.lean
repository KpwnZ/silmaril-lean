module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Observation
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Worklist
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Witness

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement

variable {N M m : Nat} (g : UnitTable N m) (h : UnitTable M m)
  (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m)

private theorem inspect_eq {t : Task N M m} (nonspin : t.1 ≠ .jump 0) :
    inspect t = classify t := by
  obtain ⟨l,r⟩ := t
  cases l with
  | exit e v => rfl
  | jump i =>
    change ResidualAction.jump i ≠ ResidualAction.jump 0 at nonspin
    simp only [inspect, ite_eq_right (fun e => nonspin (congrArg ResidualAction.jump e))]

private theorem inspect_nonspin {t : Task N M m} (unfinished : inspect t ≠ .done) :
    t.1 ≠ .jump 0 := by
  obtain ⟨l,r⟩ := t
  intro e
  change l = .jump 0 at e
  subst l
  exact unfinished (by simp [inspect])

private theorem requests_at {t : Task N M m} {p : Pair N M} (req : inspect t = .requests p) :
    t.1 = .jump p.1.succ ∧ t.2 = .jump p.2.succ := by
  have nonspin := inspect_nonspin (t := t) (by rw [req]; intro impossible; cases impossible)
  exact Check.classified ((inspect_eq nonspin).symm.trans req)

private theorem ready_refines {seen : Finset (Pair N M)} {l : ResidualAction N m} {r : ResidualAction M m}
    (ready : Ready inspect seen (l,r)) :
    ActionRefines (fun i j => (i,j) ∈ seen) l r := by
  by_cases spin : l = .jump 0
  · subst l
    exact .spin r
  · have eq := inspect_eq (t := (l,r)) spin
    unfold Ready at ready
    rw [eq] at ready
    have matched : ActionMatch (fun i j => (i,j) ∈ seen) l r := Check.aligned ready
    cases matched with
    | spin => exact .spin _
    | exit e v => exact .exit e v
    | request i j rel => exact .request i j rel

theorem accepted_simulation_proof (ok : included g h a b = true) :
    ∃ R : Fin N → Fin M → Prop, (∀ q, ActionRefines R (a q) (b q)) ∧
      ∀ i j, R i j → g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
        ∀ tag pl, ActionRefines R (g.reply i tag pl) (h.reply j tag pl) := by
  obtain ⟨seen,roots,steps⟩ := accepted_worklist_proof g h inspect a b ok
  refine ⟨fun i j => (i,j) ∈ seen, fun q => ready_refines (roots q), ?_⟩
  intro i j related
  obtain ⟨tags,arms⟩ := steps (i,j) related
  exact ⟨tags.1,tags.2,fun tag pl => ready_refines (arms tag pl)⟩

theorem accepted_subset_proof (ok : included g h a b = true) (q : Bool) :
    ActionSubset g h (a q) (b q) := by
  obtain ⟨R,roots,steps⟩ := accepted_simulation_proof g h a b ok
  exact relation_subset_proof g h steps (roots q)

private def LeftOnly (t : Task N M m) : Prop :=
  ∃ o, peek g t.1 = some o ∧ peek h t.2 ≠ some o

private theorem left_peek {t : Task N M m} (nonspin : t.1 ≠ .jump 0)
    (different : peek g t.1 ≠ peek h t.2) : LeftOnly g h t := by
  have present : ∃ o, peek g t.1 = some o := by
    cases e : t.1 with
    | exit i v => exact ⟨_, rfl⟩
    | jump i =>
      induction i using Fin.cases with
      | zero => exact (nonspin e).elim
      | succ i => exact ⟨_, rfl⟩
  obtain ⟨o,l⟩ := present
  exact ⟨o,l,fun r => different (l.trans r.symm)⟩

private theorem clash_left (t : Task N M m) (clash : inspect t = .clash) : LeftOnly g h t := by
  have nonspin := inspect_nonspin (t := t) (by rw [clash]; intro impossible; cases impossible)
  exact left_peek g h nonspin (Check.clash_peek g h t ((inspect_eq nonspin).symm.trans clash))

private theorem tag_left (t : Task N M m) (p : Pair N M) (req : inspect t = .requests p)
    (tags : ¬(g.opcode p.1 = h.opcode p.2 ∧ g.query p.1 = h.query p.2)) : LeftOnly g h t := by
  have nonspin := inspect_nonspin (t := t) (by rw [req]; intro impossible; cases impossible)
  exact left_peek g h nonspin (Check.tag_clash g h ((inspect_eq nonspin).symm.trans req) tags)

theorem rejection_proof :
    included g h a b = false ↔ ∃ w, counterexample g h a b = some w ∧ w.onLeft = true ∧
      w.Distinguishes g h a b := by
  have spec := search_spec_with g h a b inspect (LeftOnly g h) (clash_left g h)
    (fun _ _ => requests_at) (tag_left g h)
  unfold included counterexample
  cases result : searchWith inspect g h a b with
  | accept => simp [Result.isAccept]
  | exhausted =>
    rw [result] at spec
    exact (show False from spec).elim
  | mismatch item =>
    rw [result] at spec
    have step : Follows g h a b item ∧ LeftOnly g h item.task := spec
    obtain ⟨followed, observed, left, right⟩ := step
    refine ⟨fun _ => ⟨⟨item.input,item.word,observed,true⟩,by simp [left],rfl,?_⟩,fun _ => rfl⟩
    simp only [Witness.Distinguishes, Witness.DistinguishesRegions, ↓reduceIte, UnitTable.enter, selected_observe]
    have word := followed observed.outcome 1
    rw [mul_one] at word
    rw [word.1, word.2, peek_spec, peek_spec]
    exact ⟨left,right⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement
