module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.BoundSimulation.OrdinarySquare.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.BinaryFold.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Tripling.Components.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.ExitPacking.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PositionalRounds

open Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.DeBruijn (lift)
open CategoryTheory CategoryTheory.Limits
open Paper.BoundSimulation (stepArrow stepArrow_thenLocal iterate_stepArrow thenLocal thenLocal_typed
  regionLocalMap stepFeedback_typed localFeedback_typed)
open Paper.Extension.Singleton (iterateChosen_projectStep projectStep ofRegion_eq_iff
  ofRegion_packExits_eq_iff)
open Paper.Extension.Singleton.ThreeCycle (projectStep_thenOnRepeat)
open Paper.WithCaseReturns.BinaryFold (JoinedStep double_step)
open Paper.WithAdministrativeReturns.WithGuardedTablePacking (tagExits tagExits_entry packExits_cfg)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε) {A B : τ}

set_option hygiene false in
local notation "E" => JoinedStep (τ := τ) (Φ := Φ) pe

set_option backward.isDefEq.respectTransparency false in
private theorem grouped_single {p : Region Φ} (hp : ValueBranches [A] p [A, B]) :
    Paper.WithCaseReturns.BinaryFold.Eqv pe [A]
      (feedbackRegion [A] (fun _ => thenLocal p p) 0) (feedbackRegion [A] (fun _ => p) 0) [B] := by
  have eq := double_step pe (projectStep E (stepArrow hp))
  have batch : Paper.TypeCategory.ComponentTripling.thenOnRepeat (stepArrow hp) (stepArrow hp) =
      stepArrow (thenLocal_typed hp hp) := (stepArrow_thenLocal hp hp).symm
  rw [← projectStep_thenOnRepeat, batch, iterateChosen_projectStep, iterateChosen_projectStep,
    iterate_stepArrow, iterate_stepArrow] at eq
  exact (ofRegion_eq_iff E (stepFeedback_typed (thenLocal_typed hp hp)) (stepFeedback_typed hp)).1 eq

omit [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] in
private theorem rename_arg (ρ : Nat → Nat) (h : ρ 0 = 0) (i : Nat) :
    (packedExitArg i (.var 0 : Tm Φ)).rename ρ = packedExitArg i (.var 0) := by
  induction i with
  | zero => simp only [packedExitArg, Tm.rename, h]
  | succ i ih => simp only [packedExitArg, Tm.rename, ih]

omit [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] in
private theorem rename_tag (ρ : Nat → Nat) (h : ρ 0 = 0) :
    (fun i => (tagExits 1 i : Region Φ).renameVars ρ) = tagExits 1 := by
  funext i
  cases i with
  | zero => simp only [tagExits, liftLSubstN, liftLSubst, labelId, renameVars, Tm.rename, h]
  | succ i =>
    simp only [tagExits, liftLSubstN, liftLSubst, renameLabels, renameVars, rename_arg ρ h]

omit [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] in
private theorem pack_feedback (A : τ) (p : Region Φ) :
    (feedbackRegion [A] (fun _ => p) 0).packExits =
      feedbackRegion [A] (fun _ => p.lsubst (tagExits 1)) 0 := by
  unfold feedbackRegion cfgEntryContinuations
  rw [packExits_cfg]
  congr 1
  funext i
  rw [renameVars_lsubst, rename_tag _ rfl]
  change (p.renameVars (lift Nat.succ)).lsubst (liftLSubstVars (tagExits 1)) = _
  rw [show (liftLSubstVars (tagExits 1) : Nat → Region Φ) = tagExits 1 from rename_tag _ rfl]

omit [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] in
private theorem tag_thenLocal (p q : Region Φ) :
    (thenLocal p q).lsubst (tagExits 1) =
      thenLocal (p.lsubst (tagExits 1)) (q.lsubst (tagExits 1)) := by
  unfold thenLocal
  rw [lsubst_comp, lsubst_comp]
  congr 1
  funext i
  cases i with
  | zero =>
    change ((q.renameVars (lift Nat.succ)).lsubst (liftLSubstVars (tagExits 1))) = _
    rw [show (liftLSubstVars (tagExits 1) : Nat → Region Φ) = tagExits 1 from rename_tag _ rfl]
    change _ = compLSubst labelId (liftLSubstVars (regionLocalMap (q.lsubst (tagExits 1)))) 0
    rw [compLSubst_id_left]
    change _ = (q.lsubst (tagExits 1)).renameVars (lift Nat.succ)
    rw [renameVars_lsubst, rename_tag _ rfl]
  | succ i =>
    calc
      _ = tagExits 1 (i + 1) := congrFun (compLSubst_id_left (tagExits 1)) (i + 1)
      _ = _ := rfl

theorem grouped {L : LCtx τ} {p : Region Φ} (hp : ValueBranches [A] p (A :: L)) :
    Paper.WithCaseReturns.BinaryFold.Eqv pe [A]
      (feedbackRegion [A] (fun _ => thenLocal p p) 0) (feedbackRegion [A] (fun _ => p) 0) L := by
  have tagged : ValueBranches [A] (p.lsubst (tagExits 1)) [A, packedExitType L] :=
    tagExits_entry (fun _ : Fin 1 => A) hp
  have h := grouped_single pe tagged
  rw [← tag_thenLocal, ← pack_feedback, ← pack_feedback] at h
  exact (ofRegion_packExits_eq_iff E (localFeedback_typed (thenLocal_typed hp hp)) (localFeedback_typed hp)).1
    ((ofRegion_eq_iff E _ _).2 h)

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PositionalRounds
