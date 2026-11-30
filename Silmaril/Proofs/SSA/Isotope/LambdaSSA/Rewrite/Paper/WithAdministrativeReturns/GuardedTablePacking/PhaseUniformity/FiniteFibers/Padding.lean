module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.FiniteFibers.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.FiniteFibers.Uniform
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Sum
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.TableMorphism

/-! # Literal unreachable padding and the uniform copy count -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.FiniteFibers

open BinaryFibers (Fiber)
open WithPhaseUniformity (ofTablePacking)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.Tables
  (joinIdx_front joinIdx_tail idx_cases)

variable {N K P n : Nat} {source : NTable N} {target : NTable K}
  {ρ : Fin (N + 1) → Fin (K + 1)}

private def splitRows (P N : Nat) :
    Fin (N + (P + 1) + 1) ≃ (Fin (P + 1) ⊕ Fin (N + 1)) where
  toFun := joinIdx P Sum.inl Sum.inr
  invFun := Sum.elim (frontIdx P) (tailIdx P)
  left_inv x := by
    rcases idx_cases P x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [joinIdx_front]; rfl
    · rw [joinIdx_tail]; rfl
  right_inv x := by
    cases x with
    | inl i => exact joinIdx_front P _ _ i
    | inr i => exact joinIdx_tail P _ _ i

private abbrev PaddedFiber (ρ : Fin (N + 1) → Fin (K + 1)) (n : Nat) (j : Fin (K + 1)) :=
  Fin (n + 1 - Fintype.card (Fiber ρ j)) ⊕ Fiber ρ j

private def indexedFibers (ρ : Fin (N + 1) → Fin (K + 1)) (n : Nat) :
    (Missing ρ n ⊕ Fin (N + 1)) ≃ Σ j, PaddedFiber ρ n j where
  toFun := Sum.elim (fun j => ⟨j.1, .inl j.2⟩) (fun i => ⟨ρ i, .inr ⟨i, rfl⟩⟩)
  invFun
    | ⟨j, .inl p⟩ => .inl ⟨j, p⟩
    | ⟨_, .inr i⟩ => .inr i.val
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨j, p | ⟨i, rfl⟩⟩ <;> rfl

private def phaseSlots (K n : Nat) : (Σ _ : Fin (K + 1), Fin (n + 1)) ≃ (Fin (n + 1) × Fin (K + 1)) where
  toFun p := (p.2, p.1)
  invFun p := ⟨p.2, p.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem padded_card (bound : ∀ j, Fintype.card (Fiber ρ j) ≤ n + 1)
    (j : Fin (K + 1)) : Fintype.card (PaddedFiber ρ n j) = n + 1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Nat.sub_add_cancel (bound j)]

private noncomputable def copyLayout (bound : ∀ j, Fintype.card (Fiber ρ j) ≤ n + 1) :
    (Missing ρ n ⊕ Fin (N + 1)) ≃ (Fin (n + 1) × Fin (K + 1)) :=
  (indexedFibers ρ n).trans
    ((Equiv.sigmaCongrRight fun j => Fintype.equivFinOfCardEq (padded_card bound j)).trans (phaseSlots K n))

private theorem forget_layout (bound : ∀ j, Fintype.card (Fiber ρ j) ≤ n + 1)
    (x : Missing ρ n ⊕ Fin (N + 1)) :
    (copyLayout bound x).2 = x.elim Sigma.fst ρ := by
  cases x <;> rfl

theorem closed_tail_proof (classes : Fin (P + 1) → Fin (K + 1)) (pick : Fin (K + 1) → Fin (N + 1)) :
    source.ClosedTail (paddedTable source target classes pick) := by
  refine ⟨rfl, ?_, ?_⟩
  · exact fun i => joinIdx_tail P _ _ i
  · exact fun i tag => joinIdx_tail P _ _ i

theorem prefix_unreachable_proof (classes : Fin (P + 1) → Fin (K + 1)) (pick : Fin (K + 1) → Fin (N + 1))
    (i : Fin (P + 1)) : ¬ (paddedTable source target classes pick).Reachable (frontIdx P i) := by
  intro reachable
  obtain ⟨j, _, hit⟩ := (closed_tail_proof classes pick).reachable_iff.1 reachable
  have separated := congrArg (splitRows P N) hit
  change joinIdx P Sum.inl Sum.inr (tailIdx P j) = joinIdx P Sum.inl Sum.inr (frontIdx P i) at separated
  rw [joinIdx_tail, joinIdx_front] at separated
  cases separated

private theorem padded_simulation (sim : RowSimulation source target ρ)
    (classes : Fin (P + 1) → Fin (K + 1)) (pick : Fin (K + 1) → Fin (N + 1))
    (rightInv : Function.RightInverse pick ρ) :
    RowSimulation (paddedTable source target classes pick) target (paddedMap ρ classes) := by
  have tail (i : Fin (N + 1)) : paddedMap ρ classes (tailIdx P i) = ρ i := joinIdx_tail P _ _ i
  have front (i : Fin (P + 1)) : paddedMap ρ classes (frontIdx P i) = classes i := joinIdx_front P _ _ i
  refine ⟨(tail source.start).trans sim.start, ?_, ?_⟩
  · intro i
    rcases idx_cases P i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [paddedTable, joinIdx_front, front]
    · simp only [paddedTable, joinIdx_tail, tail, sim.label]
  · intro i tag
    rcases idx_cases P i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [paddedTable, joinIdx_front, front]
      cases target.branch (classes j) tag with
      | exit => rfl
      | goto q => exact congrArg NLeaf.goto ((tail (pick q)).trans (rightInv q))
    · simp only [paddedTable, joinIdx_tail, tail, ← sim.branch]
      cases source.branch j tag with
      | exit => rfl
      | goto q => exact congrArg NLeaf.goto (tail q)

theorem padded_uniform_proof (sim : RowSimulation source target ρ)
    (bound : ∀ j, Fintype.card (Fiber ρ j) ≤ n + 1)
    (indices : Fin (P + 1) ≃ Missing ρ n) (pick : Fin (K + 1) → Fin (N + 1))
    (rightInv : Function.RightInverse pick ρ) :
    (paddedTable source target (fun i => (indices i).1) pick).UniformCopies target
      (paddedMap ρ (fun i => (indices i).1)) n := by
  let classes : Fin (P + 1) → Fin (K + 1) := fun i => (indices i).1
  refine ⟨padded_simulation sim classes pick rightInv, ?_⟩
  let split := (splitRows P N).trans (Equiv.sumCongr indices (Equiv.refl _))
  refine ⟨split.trans (copyLayout bound), ?_⟩
  intro i
  change (copyLayout bound (split i)).2 = _
  rw [forget_layout]
  rcases idx_cases P i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · change ((Equiv.sumCongr indices (Equiv.refl _)) (joinIdx P Sum.inl Sum.inr (frontIdx P j))).elim Sigma.fst ρ = _
    rw [joinIdx_front, paddedMap, joinIdx_front]
    rfl
  · change ((Equiv.sumCongr indices (Equiv.refl _)) (joinIdx P Sum.inl Sum.inr (tailIdx P j))).elim Sigma.fst ρ = _
    rw [joinIdx_tail, paddedMap, joinIdx_tail]
    rfl

theorem replay_bounded_proof (sim : RowSimulation source target ρ) (onto : Function.Surjective ρ)
    (bound : ∀ j, Fintype.card (Fiber ρ j) ≤ n + 1) :
    WithPhaseUniformity.Eqv false [Bit] source.source target.source [Bit] := by
  by_cases some : Nonempty (Missing ρ n)
  · let P := Fintype.card (Missing ρ n) - 1
    have pos := Fintype.card_pos_iff.mpr some
    let indices : Fin (P + 1) ≃ Missing ρ n :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin]; dsimp [P]; omega)
    let pick (j : Fin (K + 1)) := (onto j).choose
    have rightInv : Function.RightInverse pick ρ := fun j => (onto j).choose_spec
    have delete := (closed_tail_proof (source := source) (target := target)
      (fun i => (indices i).1) pick).replay
    exact (ofTablePacking false delete).symm.trans
      (UniformCopies.replay_proof (padded_uniform_proof sim bound indices pick rightInv))
  · let _ : IsEmpty (Missing ρ n) := ⟨fun x => some ⟨x⟩⟩
    have cert : source.UniformCopies target ρ n := by
      refine ⟨sim, (Equiv.emptySum _ _).symm.trans (copyLayout bound), ?_⟩
      intro i
      exact forget_layout bound (.inr i)
    exact UniformCopies.replay_proof cert

theorem replay_proof (sim : RowSimulation source target ρ) (onto : Function.Surjective ρ) :
    WithPhaseUniformity.Eqv false [Bit] source.source target.source [Bit] := by
  apply replay_bounded_proof (n := N) sim onto
  intro j
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (α := Fiber ρ j)
    (β := Fin (N + 1)) Subtype.val Subtype.val_injective

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.FiniteFibers
