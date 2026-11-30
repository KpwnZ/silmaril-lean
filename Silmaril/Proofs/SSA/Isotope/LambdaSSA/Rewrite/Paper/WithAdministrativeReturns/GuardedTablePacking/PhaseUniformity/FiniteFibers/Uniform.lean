module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.FiniteFibers.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.Composite.Completion.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RouterTables

/-! # Expose the copies of the entire target state sum -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.UniformCopies

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory (ofType ofRegion ofRegion_comp iterate classFold phaseType phaseInj phaseInj_base
  phaseInj_zero phaseInj_succ phaseFold constIso famDesc famInj famInj_famDesc famDesc_comp famDesc_famInj
  sumDesc sumInr sumInl_sumDesc sumInr_sumDesc)
open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithAdministrativeReturns.WithGuardedTablePacking.BitLoop (State)
open WithPhaseUniformity (projection fold_uniform uniform_conj ofTablePacking)
open CfgEta.TypeCategory (seqValueBranches)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.Tables

set_option backward.isDefEq.respectTransparency false

local notation "X" => ofType (Φ := signature.Instr)
local notation "F" => projection (τ := Ty Empty) (Φ := signature.Instr) false

variable {N K n : Nat}

private noncomputable def phaseDesc (A : Ty Empty) (k : Nat) {T : Ty Empty}
    (legs : Fin (k + 1) → (X A ⟶ X T)) : X (phaseType A k) ⟶ X T :=
  (constIso A k).inv ≫ famDesc k (fun _ => A) legs

private theorem inj_desc (A : Ty Empty) (k : Nat) {T : Ty Empty} (legs : Fin (k + 1) → (X A ⟶ X T))
    (i : Fin (k + 1)) : phaseInj A k i ≫ phaseDesc A k legs = legs i := by
  simp only [phaseInj, phaseDesc, Category.assoc, Iso.hom_inv_id_assoc, famInj_famDesc]

private theorem desc_comp (A : Ty Empty) (k : Nat) {T U : Ty Empty} (legs : Fin (k + 1) → (X A ⟶ X T))
    (f : X T ⟶ X U) : phaseDesc A k legs ≫ f = phaseDesc A k (fun i => legs i ≫ f) := by
  simp only [phaseDesc, Category.assoc, famDesc_comp]

private theorem phase_ext (A : Ty Empty) (k : Nat) {T : Ty Empty} {f g : X (phaseType A k) ⟶ X T}
    (e : ∀ i, phaseInj A k i ≫ f = phaseInj A k i ≫ g) : f = g := by
  have identity : phaseDesc A k (phaseInj A k) = 𝟙 _ := by
    change (constIso A k).inv ≫ famDesc k (fun _ => A)
      (fun i => famInj k (fun _ => A) i ≫ (constIso A k).hom) = 𝟙 _
    rw [← famDesc_comp, famDesc_famInj, Category.id_comp, Iso.inv_hom_id]
  calc
    f = phaseDesc A k (fun i => phaseInj A k i ≫ f) := by rw [← desc_comp, identity, Category.id_comp]
    _ = phaseDesc A k (fun i => phaseInj A k i ≫ g) := congrArg (phaseDesc A k) (funext e)
    _ = g := by rw [← desc_comp, identity, Category.id_comp]

private theorem phase_fold (A : Ty Empty) : ∀ (k : Nat) (i : Fin (k + 1)),
    phaseInj (Φ := signature.Instr) A k i ≫ phaseFold A k = 𝟙 _
  | 0, i => by rw [Fin.eq_zero i, phaseInj_base, Category.id_comp]; rfl
  | k + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [phaseInj_zero]
      exact sumInl_sumDesc (𝟙 (X A)) (phaseFold A k)
    · rw [phaseInj_succ, Category.assoc]
      change phaseInj A k j ≫ sumInr A (phaseType A k) ≫ sumDesc (𝟙 _) (phaseFold A k) = _
      rw [sumInr_sumDesc, phase_fold A k]

private noncomputable def copyInj (j : Fin (n + 1) × Fin (K + 1)) :
    X State ⟶ X (phaseType (States K) n) :=
  injArr K j.2 ≫ phaseInj (States K) n j.1

variable (e : Fin (N + 1) ≃ (Fin (n + 1) × Fin (K + 1)))

private noncomputable def toCopies : X (States N) ⟶ X (phaseType (States K) n) :=
  phaseDesc State N (copyInj ∘ e)

private noncomputable def fromCopies : X (phaseType (States K) n) ⟶ X (States N) :=
  phaseDesc (States K) n fun p => phaseDesc State K fun j => injArr N (e.symm (p, j))

private theorem to_copies_at (i : Fin (N + 1)) : injArr N i ≫ toCopies e = copyInj (e i) := by
  rw [injArr_phase, toCopies, inj_desc]
  rfl

private theorem from_copies_at (j : Fin (n + 1) × Fin (K + 1)) :
    copyInj j ≫ fromCopies e = injArr N (e.symm j) := by
  rw [copyInj, Category.assoc, fromCopies, inj_desc, injArr_phase, inj_desc]

private noncomputable def copyIso : X (States N) ≅ X (phaseType (States K) n) where
  hom := toCopies e
  inv := fromCopies e
  hom_inv_id := by
    apply inj_ext N
    intro i
    rw [← Category.assoc, to_copies_at, from_copies_at, Equiv.symm_apply_apply, Category.comp_id]
  inv_hom_id := by
    apply phase_ext (States K) n
    intro p
    apply inj_ext K
    intro j
    rw [← Category.assoc (injArr K j) (phaseInj (States K) n p)]
    change copyInj (p, j) ≫ fromCopies e ≫ toCopies e = injArr K j ≫ phaseInj (States K) n p ≫ 𝟙 _
    rw [← Category.assoc, from_copies_at, to_copies_at, Equiv.apply_symm_apply, Category.comp_id]
    rfl

private theorem copyIso_fold (ρ : Fin (N + 1) → Fin (K + 1)) (spec : ∀ i, (e i).2 = ρ i) :
    (copyIso e).hom ≫ phaseFold (States K) n = classFold State ρ := by
  apply inj_ext N
  intro i
  change injArr N i ≫ toCopies e ≫ phaseFold (States K) n = _
  rw [← Category.assoc, to_copies_at, copyInj, Category.assoc, phase_fold, Category.comp_id, spec, class_inj]

private theorem copy_uniform (ρ : Fin (N + 1) → Fin (K + 1)) (spec : ∀ i, (e i).2 = ρ i)
    (f : X (States N) ⟶ X Bit ⨿ X (States N)) (g : X (States K) ⟶ X Bit ⨿ X (States K))
    (square : f ≫ coprod.map (𝟙 _) (classFold State ρ) = classFold State ρ ≫ g) :
    (F).map (iterate f) = (F).map (classFold State ρ ≫ iterate g) := by
  have erases : (copyIso e).hom ≫ phaseFold (States K) n ≫ (Iso.refl (X (States K))).hom =
      classFold State ρ := by
    rw [Iso.refl_hom, Category.comp_id, copyIso_fold e ρ spec]
  have folded := uniform_conj false (copyIso e) (Iso.refl (X (States K))) (phaseFold (States K) n)
    (fold_uniform false n) f g (by rw [erases]; exact square)
  rwa [erases] at folded

private theorem rename_act (ρ : Fin (N + 1) → Fin (K + 1)) (leaf : NLeaf N) (b : Bool) :
    (leaf.rename ρ).toAct b = (leaf.toAct b).map ρ := by
  cases leaf <;> rfl

theorem replay_proof {source : NTable N} {target : NTable K}
    {ρ : Fin (N + 1) → Fin (K + 1)} (cert : source.UniformCopies target ρ n) :
    WithPhaseUniformity.Eqv false [Bit] source.source target.source [Bit] := by
  obtain ⟨layout, spec⟩ := cert.layout
  let s := source.router
  let t := target.router
  let m := classFold (Φ := signature.Instr) State ρ
  have prog (i : Fin (N + 1)) : s.prog i = t.prog (ρ i) := by
    simp only [s, t, NTable.router, Router.ofLabels, cert.label]
  have act (i : Fin (N + 1)) (tag pl : Bool) : t.act (ρ i) tag pl = (s.act i tag pl).map ρ := by
    have e := congrArg (NLeaf.toAct · pl) (cert.branch i tag).symm
    cases tag <;> simpa only [s, t, NTable.router, Router.ofLabels, NTable.act, rename_act] using e
  have square := rows_square s.rows_typed t.rows_typed m ρ (class_inj ρ)
    (router_row_map s t m ρ (class_inj ρ) prog act)
  have loops := copy_uniform layout ρ spec _ _ square
  have entered : (F).map (ofRegion (s.entered_typed source.start)) =
      (F).map (ofRegion (t.entered_typed target.start)) := by
    change (F).map (ofRegion (dispatchEntered_typed s.rows_typed source.start)) =
      (F).map (ofRegion (dispatchEntered_typed t.rows_typed target.start))
    rw [dispatchEntered_arrow s.rows_typed source.start, dispatchEntered_arrow t.rows_typed target.start,
      dispatchLoop_arrow s.rows_typed, dispatchLoop_arrow t.rows_typed,
      (F).map_comp, loops, ← (F).map_comp, ← Category.assoc, class_inj, cert.start]
  let hs := seqValueBranches bitState_typed (s.entered_typed source.start)
  let ht := seqValueBranches bitState_typed (t.entered_typed target.start)
  have underEntry : (F).map (ofRegion hs) = (F).map (ofRegion ht) := by
    rw [← ofRegion_comp bitState_typed (s.entered_typed source.start) hs,
      ← ofRegion_comp bitState_typed (t.entered_typed target.start) ht,
      (F).map_comp, (F).map_comp, entered]
  have replay := (Paper.Extension.Singleton.ofRegion_eq_iff (WithPhaseUniformity.Step false) hs ht).1 underEntry
  exact (ofTablePacking false source.source_eqv_entered).trans
    (replay.trans (ofTablePacking false target.source_eqv_entered).symm)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.UniformCopies
