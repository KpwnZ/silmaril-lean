module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Witness

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement

open Paper.WithCaseBind.BitQuery.RequestTree (Word event)

variable {N M m : Nat} (g : UnitTable N m) (h : UnitTable M m)

private theorem request_outcomes (g : UnitTable N m) (i : Fin N) (r : Except RequestTag TwoExitPoll.Result) (w : Word) :
    (r,w) ∈ (action g.row (.jump i.succ)).outcomes ↔
      (r = .error (g.opcode i,g.query i) ∧ w = 1) ∨
      ∃ tag pl tail, (r,tail) ∈ (action g.row (g.reply i tag pl)).outcomes ∧
        FreeMonoid.of (event (g.opcode i) (g.query i) (tag,pl)) * tail = w := by
  rw [action_jump, UnitTable.row, Fin.cases_succ, UnitTable.requestRow, plan_ask_outcomes]
  have unit (x : ResidualAction N m) : unitAction (ResidualAction.toTransfer x) = x := by cases x <;> rfl
  have arm_eq (tag pl : Bool) : plan g.row (arm tag pl
      (.stop (ResidualAction.toTransfer (g.reply i false false)))
      (.stop (ResidualAction.toTransfer (g.reply i false true)))
      (.stop (ResidualAction.toTransfer (g.reply i true false)))
      (.stop (ResidualAction.toTransfer (g.reply i true true)))) =
      action g.row (g.reply i tag pl) := by
    cases tag <;> cases pl <;> simp only [arm, Bool.false_eq_true, ↓reduceIte, plan_stop, unit]
  simp only [arm_eq]

private theorem peek_of_subset {a : ResidualAction N m} {b : ResidualAction M m}
    {o : Observed m} (incl : ActionSubset g h a b) (seen : peek g a = some o) : peek h b = some o :=
  (peek_spec h b o).1 (incl ((peek_spec g a o).2 seen))

theorem request_subset_proof (i : Fin N) (j : Fin M) :
    ActionSubset g h (.jump i.succ) (.jump j.succ) ↔
      g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
        ∀ tag pl, ActionSubset g h (g.reply i tag pl) (h.reply j tag pl) := by
  constructor
  · intro incl
    have same := peek_of_subset g h incl (o := .pending (g.opcode i) (g.query i)) rfl
    change some (Observed.pending (h.opcode j) (h.query j)) = some _ at same
    obtain ⟨op, query⟩ := Observed.pending.inj (Option.some.inj same.symm)
    refine ⟨op,query,fun tag pl (r,w) seen => ?_⟩
    have right := incl ((response g i tag pl r w).2 seen)
    rw [op,query] at right
    exact (response h j tag pl r w).1 right
  · rintro ⟨op,query,arms⟩ ⟨r,w⟩ seen
    apply (request_outcomes h j r w).2
    rcases (request_outcomes g i r w).1 seen with pending | ⟨tag,pl,tail,observed,word⟩
    · exact .inl (by simpa only [op,query] using pending)
    · exact .inr ⟨tag,pl,tail,arms tag pl observed,by simpa only [op,query] using word⟩

theorem action_subset_proof (a : ResidualAction N m) (b : ResidualAction M m) :
    ActionSubset g h a b ↔
      ActionRefines (fun i j => g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
        ∀ tag pl, ActionSubset g h (g.reply i tag pl) (h.reply j tag pl)) a b := by
  constructor
  · intro incl
    cases a with
    | exit e v =>
      have rhs := peek_of_subset g h incl (o := .returned e v) rfl
      cases b with
      | exit e' v' =>
        obtain ⟨rfl,rfl⟩ := Observed.returned.inj (Option.some.inj rhs)
        exact .exit _ _
      | jump j => induction j using Fin.cases <;> cases rhs
    | jump i =>
      induction i using Fin.cases with
      | zero => exact .spin _
      | succ i =>
        have rhs := peek_of_subset g h incl (o := .pending (g.opcode i) (g.query i)) rfl
        cases b with
        | exit e v => cases rhs
        | jump j =>
          induction j using Fin.cases with
          | zero => cases rhs
          | succ j => exact .request i j ((request_subset_proof g h i j).1 incl)
  · intro aligned
    cases aligned with
    | spin b =>
      unfold ActionSubset
      rw [spin_empty g.row rfl]
      exact Set.empty_subset _
    | exit e v =>
      unfold ActionSubset
      rw [action_exit, action_exit]
    | request i j related => exact (request_subset_proof g h i j).2 related

theorem relation_subset_proof {R : Fin N → Fin M → Prop}
    (step : ∀ i j, R i j → g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
      ∀ tag pl, ActionRefines R (g.reply i tag pl) (h.reply j tag pl))
    {a : ResidualAction N m} {b : ResidualAction M m} (rel : ActionRefines R a b) :
    ActionSubset g h a b := by
  intro outcome seen
  obtain ⟨r,w⟩ := outcome
  generalize size : (FreeMonoid.toList w).length = n
  induction n using Nat.strong_induction_on generalizing a b w with
  | ind n ih =>
    cases rel with
    | spin b => rw [spin_empty g.row rfl] at seen; exact seen.elim
    | exit e v => rwa [action_exit h.row, ← action_exit g.row]
    | request i j related =>
      obtain ⟨op,query,arms⟩ := step i j related
      apply (request_outcomes h j r w).2
      rcases (request_outcomes g i r w).1 seen with pending | ⟨tag,pl,tail,observed,word⟩
      · exact .inl (by simpa only [op,query] using pending)
      · have shorter : (FreeMonoid.toList tail).length < n := by
          rw [← word] at size
          simp at size
          omega
        exact .inr ⟨tag,pl,tail,ih _ shorter (arms tag pl) tail observed rfl,
          by simpa only [op,query] using word⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement
