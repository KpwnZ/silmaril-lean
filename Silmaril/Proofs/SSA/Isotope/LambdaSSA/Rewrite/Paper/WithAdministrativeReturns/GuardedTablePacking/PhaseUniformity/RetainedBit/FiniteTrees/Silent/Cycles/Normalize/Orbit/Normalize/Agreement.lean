module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Normalize.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Normalize.Certificates

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

variable {K m : Nat}

theorem computed_rank_agreement_proof {t : Table K m} (c : Closed t)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s) :
    t.computedHops.rank = (c.ranked marks).rank := by
  funext i
  induction i using Fin.cases with
  | zero => exact (c.ranked_at_zero marks).symm
  | succ j =>
    let s := residualState j
    have correct := t.classifySilent_correct s
    change (t.classifySilent s).distance + 1 = (c.ranked marks).rank j.succ
    have indexed : residualIndex s = j := residualIndex_state j
    rw [← indexed]
    cases e : t.classifySilent s with
    | landed n l =>
      rw [e] at correct
      exact (c.ranked_at_landing marks s correct.1 correct.2).symm
    | repeated i j v =>
      rw [e] at correct
      exact (c.ranked_at_divergence marks s (OrbitResult.repeated_diverges correct)).symm

private theorem closed_index_finite {t : Table K m} (c : Closed t)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s) {s : State K} (finite : ¬t.Diverges s) :
    c.index s = (residualIndex s).succ := by
  have unmarked : c.marked s = false := Bool.eq_false_iff.2 (fun e => finite ((marks s).1 e))
  simp [Closed.index, unmarked]

private theorem resolves_landing {t : Table K m} (c : Closed t) (h : RankedHops c.row)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s)
    {s : State K} {n : Nat} {l : Landing K m}
    (lands : (OrbitResult.landed n l).Correct t s) :
    h.resolve (c.index s) = (OrbitResult.landed n l).target := by
  induction n generalizing s
  all_goals
    have index := closed_index_finite c marks (landed_not_diverges lands)
    have nz : c.index s ≠ 0 := by rw [index]; exact Fin.succ_ne_zero _
    have row : c.row (c.index s) = mapPlan c.map (t.plan s) := by
      rw [index]
      simp [Closed.row, residualState_index]
  case zero =>
    have hits : t.silentStep s = .inl l := lands.2
    rw [Table.silentStep] at hits
    cases p : t.plan s with
    | ask op q a b d e =>
      rw [p] at hits row
      cases hits
      rw [h.resolve_ask nz row, index]
      rfl
    | stop a =>
      rw [p] at hits row
      cases a with
      | jump j b => cases hits
      | exit j b =>
        cases hits
        exact h.resolve_exit nz row
  case succ n ih =>
    obtain ⟨v, hop⟩ := lands.1 0 (Nat.zero_lt_succ n)
    change t.silentStep s = .inr v at hop
    have tail := landing_after_hop hop lands
    rw [Table.silentStep] at hop
    cases p : t.plan s with
    | ask op q a b d e => rw [p] at hop; cases hop
    | stop a =>
      rw [p] at hop row
      cases a with
      | exit j b => cases hop
      | jump j b =>
        cases hop
        rw [h.resolve_hop nz row]
        cases l <;> exact ih tail

theorem computed_target_agreement_proof {t : Table K m} (c : Closed t) (h : RankedHops c.row)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s) (s : State K) :
    h.resolve (c.index s) = (t.classifySilent s).target := by
  have correct := t.classifySilent_correct s
  cases e : t.classifySilent s with
  | landed n l => rw [e] at correct; exact resolves_landing c h marks correct
  | repeated i j v =>
    rw [e] at correct
    have marked := (marks s).2 (OrbitResult.repeated_diverges correct)
    simpa only [Closed.index, marked, Bool.true_eq, ite_true, OrbitResult.target] using h.resolve_zero

private theorem redirect_agrees (t : Table K m) (a : Transfer K m) :
    t.computedHops.redirect (t.computedClosed.map a) = t.computedRedirect a := by
  cases a with
  | exit e b => rfl
  | jump j b =>
    simp only [Closed.map, RankedHops.redirect, Table.computedRedirect, Table.computedAction,
      computed_target_agreement_proof t.computedClosed t.computedHops (computed_marks_proof t)]
    cases (t.classifySilent (j,b)).target <;> rfl

private theorem map_agrees (t : Table K m) (p : Plan K m) :
    mapPlan t.computedHops.redirect (mapPlan t.computedClosed.map p) = mapPlan t.computedRedirect p := by
  induction p with
  | stop a => simp only [mapPlan, redirect_agrees]
  | ask op q a b c d ha hb hc hd => simp only [mapPlan, ha, hb, hc, hd]

theorem computed_rows_agreement_proof (t : Table K m) :
    t.computedHops.normalRows = t.computedRows := by
  funext i
  induction i using Fin.cases with
  | zero =>
    change mapPlan t.computedHops.redirect (spinPlan _ _) = spinPlan _ _
    simp only [spinPlan, mapPlan, RankedHops.redirect, t.computedHops.resolve_zero]
  | succ j =>
    exact map_agrees t (t.plan (residualState j))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
