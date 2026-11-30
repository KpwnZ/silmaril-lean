module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.BinaryFibers.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.TwoCopy.Thms
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Sum
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.TableMorphism

/-! # A singleton prefix reduces binary-sized fibers to two copies -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers

open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.Tables
  (joinIdx_front joinIdx_tail idx_cases)

variable {N K P : Nat} {source : NTable N} {target : NTable K}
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

private def indexedCopies (K : Nat) : (Σ _ : Fin (K + 1), Fin 2) ≃ (Fin (K + 1) ⊕ Fin (K + 1)) where
  toFun z := z.2.cases (.inl z.1) (fun _ => .inr z.1)
  invFun := Sum.elim (fun j => ⟨j, 0⟩) (fun j => ⟨j, 1⟩)
  left_inv z := by
    obtain ⟨j, tag⟩ := z
    fin_cases tag <;> rfl
  right_inv z := by cases z <;> rfl

private theorem forget_indexed (z : Σ _ : Fin (K + 1), Fin 2) :
    (indexedCopies K z).elim id id = z.1 := by
  obtain ⟨j, tag⟩ := z
  fin_cases tag <;> rfl

private abbrev PaddedFiber (ρ : Fin (N + 1) → Fin (K + 1)) (j : Fin (K + 1)) :=
  PLift (Fintype.card (Fiber ρ j) = 1) ⊕ Fiber ρ j

private def indexedFibers (ρ : Fin (N + 1) → Fin (K + 1)) :
    (Singletons ρ ⊕ Fin (N + 1)) ≃ Σ j, PaddedFiber ρ j where
  toFun := Sum.elim (fun j => ⟨j.val, .inl ⟨j.property⟩⟩) (fun i => ⟨ρ i, .inr ⟨i, rfl⟩⟩)
  invFun
    | ⟨j, .inl one⟩ => .inl ⟨j, one.down⟩
    | ⟨_, .inr i⟩ => .inr i.val
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨j, one | ⟨i, rfl⟩⟩ <;> rfl

private theorem padded_card (onto : Function.Surjective ρ) (two : ∀ j, Fintype.card (Fiber ρ j) ≤ 2)
    (j : Fin (K + 1)) : Fintype.card (PaddedFiber ρ j) = 2 := by
  obtain ⟨i, hi⟩ := onto j
  have pos : 0 < Fintype.card (Fiber ρ j) :=
    Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  rw [Fintype.card_sum]
  by_cases one : Fintype.card (Fiber ρ j) = 1
  · have extra : Fintype.card (PLift (Fintype.card (Fiber ρ j) = 1)) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨one⟩, fun _ => Subsingleton.elim _ _⟩
    rw [extra, one]
  · have extra : Fintype.card (PLift (Fintype.card (Fiber ρ j) = 1)) = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun x => one x.down⟩
    have size := two j
    omega

private noncomputable def copyLayout (onto : Function.Surjective ρ) (two : ∀ j, Fintype.card (Fiber ρ j) ≤ 2) :
    (Singletons ρ ⊕ Fin (N + 1)) ≃ (Fin (K + 1) ⊕ Fin (K + 1)) :=
  (indexedFibers ρ).trans
    ((Equiv.sigmaCongrRight fun j => Fintype.equivFinOfCardEq (padded_card onto two j)).trans (indexedCopies K))

private theorem forget_layout (onto : Function.Surjective ρ) (two : ∀ j, Fintype.card (Fiber ρ j) ≤ 2)
    (x : Singletons ρ ⊕ Fin (N + 1)) :
    (copyLayout onto two x).elim id id = x.elim Subtype.val ρ := by
  change (indexedCopies K _).elim id id = _
  rw [forget_indexed]
  cases x <;> rfl

theorem closed_tail_proof (indices : Fin (P + 1) ≃ Singletons ρ) (pick : Fin (K + 1) → Fin (N + 1)) :
    source.ClosedTail (paddedTable source target indices pick) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    exact joinIdx_tail P _ _ i
  · intro i tag
    exact joinIdx_tail P _ _ i

theorem prefix_unreachable_proof (indices : Fin (P + 1) ≃ Singletons ρ) (pick : Fin (K + 1) → Fin (N + 1))
    (i : Fin (P + 1)) : ¬ (paddedTable source target indices pick).Reachable (frontIdx P i) := by
  intro reachable
  obtain ⟨j, _, hit⟩ := (closed_tail_proof indices pick).reachable_iff.1 reachable
  have separated := congrArg (splitRows P N) hit
  change joinIdx P Sum.inl Sum.inr (tailIdx P j) = joinIdx P Sum.inl Sum.inr (frontIdx P i) at separated
  rw [joinIdx_tail, joinIdx_front] at separated
  cases separated

theorem padded_two_copy_proof (sim : RowSimulation source target ρ) (two : ∀ j, Fintype.card (Fiber ρ j) ≤ 2)
    (indices : Fin (P + 1) ≃ Singletons ρ) (pick : Fin (K + 1) → Fin (N + 1))
    (rightInv : Function.RightInverse pick ρ) :
    (paddedTable source target indices pick).TwoCopy target (paddedMap ρ indices) := by
  have tail (i : Fin (N + 1)) : paddedMap ρ indices (tailIdx P i) = ρ i := joinIdx_tail P _ _ i
  have front (i : Fin (P + 1)) : paddedMap ρ indices (frontIdx P i) = (indices i).val := joinIdx_front P _ _ i
  have start : paddedMap ρ indices (paddedTable source target indices pick).start = target.start :=
    (tail source.start).trans sim.start
  have label (i : Fin (N + (P + 1) + 1)) :
      (paddedTable source target indices pick).label i = target.label (paddedMap ρ indices i) := by
    rcases idx_cases P i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [paddedTable, joinIdx_front, front]
    · simp only [paddedTable, joinIdx_tail, tail, sim.label]
  have branch (i : Fin (N + (P + 1) + 1)) (tag : Bool) :
      ((paddedTable source target indices pick).branch i tag).rename (paddedMap ρ indices) =
        target.branch (paddedMap ρ indices i) tag := by
    rcases idx_cases P i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [paddedTable, joinIdx_front, front]
      cases target.branch (indices j).val tag with
      | exit => rfl
      | goto q => exact congrArg NLeaf.goto ((tail (pick q)).trans (rightInv q))
    · simp only [paddedTable, joinIdx_tail, tail, ← sim.branch]
      cases source.branch j tag with
      | exit => rfl
      | goto q => exact congrArg NLeaf.goto (tail q)
  refine ⟨⟨start, label, branch⟩, ?_⟩
  refine ⟨(splitRows P N).trans ((Equiv.sumCongr indices (Equiv.refl _)).trans
    (copyLayout rightInv.surjective two)), ?_⟩
  intro i
  change (copyLayout rightInv.surjective two ((Equiv.sumCongr indices (Equiv.refl _)) (splitRows P N i))).elim id id = _
  rw [forget_layout]
  rcases idx_cases P i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · change ((Equiv.sumCongr indices (Equiv.refl _)) (joinIdx P Sum.inl Sum.inr (frontIdx P j))).elim Subtype.val ρ = _
    rw [joinIdx_front, front]
    rfl
  · change ((Equiv.sumCongr indices (Equiv.refl _)) (joinIdx P Sum.inl Sum.inr (tailIdx P j))).elim Subtype.val ρ = _
    rw [joinIdx_tail, tail]
    rfl

theorem replay_proof (sim : RowSimulation source target ρ) (onto : Function.Surjective ρ)
    (two : ∀ j, Fintype.card (Fiber ρ j) ≤ 2) :
    WithGuardedTablePacking.Eqv false [Bit] source.source target.source [Bit] := by
  by_cases some : Nonempty (Singletons ρ)
  · let P := Fintype.card (Singletons ρ) - 1
    have pos := Fintype.card_pos_iff.mpr some
    let indices : Fin (P + 1) ≃ Singletons ρ :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin]; dsimp [P]; omega)
    let pick (j : Fin (K + 1)) := (onto j).choose
    have rightInv : Function.RightInverse pick ρ := fun j => (onto j).choose_spec
    exact (closed_tail_proof (source := source) (target := target) indices pick).replay.symm.trans
      (padded_two_copy_proof sim two indices pick rightInv).replay
  · let _ : IsEmpty (Singletons ρ) := ⟨fun x => some ⟨x⟩⟩
    have cert : source.TwoCopy target ρ := by
      refine ⟨sim, (Equiv.emptySum _ _).symm.trans (copyLayout onto two), ?_⟩
      intro i
      exact forget_layout onto two (.inr i)
    exact cert.replay

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.BinaryFibers
