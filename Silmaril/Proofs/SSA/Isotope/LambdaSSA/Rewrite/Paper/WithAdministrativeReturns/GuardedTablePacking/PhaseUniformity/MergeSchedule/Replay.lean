module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.MergeSchedule.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.SelectiveFold.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.PhaseFold.Thms

/-! # Replay finite pair merges with computed intermediate tables -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable

open Paper.WithCaseReturns.BinaryFold (foldLastIndex)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {N K M : Nat} {original : NTable N}

private theorem rename_comp (f : Fin (N + 1) → Fin (K + 1)) (g : Fin (K + 1) → Fin (M + 1))
    (leaf : NLeaf N) : (leaf.rename f).rename g = leaf.rename (g ∘ f) := by
  cases leaf <;> rfl

private theorem rename_id (leaf : NLeaf N) : leaf.rename id = leaf := by
  cases leaf <;> rfl

private theorem last_castSucc : ∀ (K : Nat) (j : Fin (K + 1)), foldLastIndex K j.castSucc = j
  | 0, j => (Fin.eq_zero j).symm
  | K + 1, j => by
    refine Fin.cases rfl (fun i => ?_) j
    exact congrArg Fin.succ (last_castSucc K i)

theorem layout_rightInverse (layout : MergeLayout K) :
    Function.RightInverse layout.pick layout.rowMap := by
  intro j
  simp only [MergeLayout.pick, MergeLayout.rowMap, Equiv.apply_symm_apply, last_castSucc,
    Equiv.symm_apply_apply]

theorem schedule_rightInverse {f : Fin (N + 1) → Fin (K + 1)} (schedule : MergeSchedule original K f) :
    Function.RightInverse schedule.pick f := by
  induction schedule with
  | done => intro j; rfl
  | merge _ layout _ before =>
    intro j
    exact (congrArg layout.rowMap (before (layout.pick j))).trans (layout_rightInverse layout j)

theorem rows_agree {f : Fin (N + 1) → Fin (K + 1)} (schedule : MergeSchedule original K f) :
    RowsAgree original f := by
  cases schedule with
  | done => exact ⟨fun _ _ e => congrArg original.label e, fun _ _ e tag => congrArg (fun i => (original.branch i tag).rename id) e⟩
  | merge _ _ check => exact check

theorem simulate_quotient {f : Fin (N + 1) → Fin (K + 1)} {pick : Fin (K + 1) → Fin (N + 1)}
    (agree : RowsAgree original f) (rightInv : Function.RightInverse pick f) :
    RowSimulation original (original.quotientBy f pick) f :=
  ⟨rfl, fun i => agree.label i _ (rightInv (f i)).symm,
    fun i tag => agree.branch i _ (rightInv (f i)).symm tag⟩

theorem simulate_output {f : Fin (N + 1) → Fin (K + 1)} (schedule : MergeSchedule original K f) :
    RowSimulation original schedule.output f :=
  simulate_quotient (rows_agree schedule) (schedule_rightInverse schedule)

theorem agrees_of_simulation {f : Fin (N + 1) → Fin (K + 1)} {target : NTable K}
    (sim : RowSimulation original target f) : RowsAgree original f := by
  constructor
  · intro i j e
    rw [sim.label i, sim.label j, e]
  · intro i j e tag
    rw [sim.branch i, sim.branch j, e]

theorem agrees_of_dependencies {f : Fin (N + 1) → Fin (K + 1)} {g : Fin (N + 1) → Fin (M + 1)}
    {target : NTable M} (sim : RowSimulation original target g)
    (refines : ∀ i j, f i = f j → g i = g j)
    (ready : ∀ i j tag p q, f i = f j →
      original.branch i tag = .goto p → original.branch j tag = .goto q → f p = f q) :
    RowsAgree original f := by
  have final := agrees_of_simulation sim
  refine ⟨fun i j eq => final.label i j (refines i j eq), ?_⟩
  intro i j eq tag
  have edge := final.branch i j (refines i j eq) tag
  cases left : original.branch i tag <;> cases right : original.branch j tag
  · rfl
  · simp [left, right, NLeaf.rename] at edge
  · simp [left, right, NLeaf.rename] at edge
  · exact congrArg NLeaf.goto (ready i j tag _ _ eq left right)

private theorem simulate_after {first : NTable K} {last : NTable M}
    {f : Fin (N + 1) → Fin (K + 1)} {g : Fin (K + 1) → Fin (M + 1)}
    {pick : Fin (K + 1) → Fin (N + 1)} (rightInv : Function.RightInverse pick f)
    (before : RowSimulation original first f) (after : RowSimulation original last (g ∘ f)) :
    RowSimulation first last g := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← before.start]
    exact after.start
  · intro j
    have l := (before.label (pick j)).symm.trans (after.label (pick j))
    simpa only [Function.comp_apply, rightInv j] using l
  · intro j tag
    have b := after.branch (pick j) tag
    rw [← rename_comp f g, before.branch] at b
    simpa only [Function.comp_apply, rightInv j] using b

private theorem replay_one {first : NTable (K + 1)} {last : NTable K} (layout : MergeLayout K)
    (sim : RowSimulation first last layout.rowMap) :
    WithGuardedTablePacking.Eqv false [Bit] first.source last.source [Bit] := by
  cases K with
  | zero =>
    have at_start (i : Fin 2) : layout.rowMap i = last.start := (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    apply PhaseFold.replay
    constructor
    · intro i
      simpa only [at_start] using sim.label i
    · intro i tag
      have eq : layout.rowMap = fun _ => last.start := funext at_start
      simpa only [eq] using sim.branch i tag
  | succ K =>
    exact SelectiveFold.replay
      ⟨⟨layout.source, layout.target, fun i => (layout.target.apply_symm_apply _).symm⟩,
        sim.start, sim.label, sim.branch⟩

private theorem eq_of_simulation_id {target : NTable N} (sim : RowSimulation original target id) :
    original = target := by
  have start : original.start = target.start := sim.start
  have label : original.label = target.label := funext sim.label
  have branch : original.branch = target.branch := funext fun i => funext fun tag =>
    (rename_id _).symm.trans (sim.branch i tag)
  cases original
  cases target
  congr

theorem output_eq_proof {f : Fin (N + 1) → Fin (K + 1)} (schedule : MergeSchedule original K f)
    {target : NTable K} (sim : RowSimulation original target f) :
    schedule.output = target :=
  eq_of_simulation_id (simulate_after (g := id) (schedule_rightInverse schedule) (simulate_output schedule) sim)

theorem replay_to_proof {f : Fin (N + 1) → Fin (K + 1)} (schedule : MergeSchedule original K f)
    {target : NTable K} (sim : RowSimulation original target f) :
    WithGuardedTablePacking.Eqv false [Bit] original.source target.source [Bit] := by
  induction schedule with
  | done =>
    cases eq_of_simulation_id sim
    exact .refl original.source_typed.hasType
  | merge before layout _ ih =>
    have first := simulate_output before
    have second := simulate_after (schedule_rightInverse before) first sim
    exact (ih first).trans (replay_one layout second)

private theorem count_le {f : Fin (N + 1) → Fin (K + 1)} (schedule : MergeSchedule original K f) :
    K ≤ N := by
  induction schedule with
  | done => exact Nat.le_refl _
  | merge _ _ _ ih => exact Nat.le_of_succ_le ih

theorem first_merge_proof {q : Nat} {source : NTable (q + 1)}
    {f : Fin (q + 2) → Fin (K + 1)} (schedule : MergeSchedule source K f) (smaller : K < q + 1) :
    ∃ ρ : Fin (q + 2) → Fin (q + 1), Function.Surjective ρ ∧ RowsAgree source ρ := by
  induction schedule with
  | done => exact (Nat.lt_irrefl _ smaller).elim
  | merge previous layout check ih =>
    cases previous with
    | done => exact ⟨layout.rowMap, (layout_rightInverse layout).surjective, check⟩
    | merge earlier _ _ =>
      have size := count_le earlier
      exact ih (by omega)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable
