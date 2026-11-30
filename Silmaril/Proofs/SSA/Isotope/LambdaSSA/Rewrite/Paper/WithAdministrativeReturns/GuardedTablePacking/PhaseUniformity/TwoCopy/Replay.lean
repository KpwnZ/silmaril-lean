module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.TwoCopy.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.BinaryFold.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Iteration.Completion.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RouterTables

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.TwoCopy

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory (ofType ofRegion ofRegion_comp iterate classFold phaseInj phaseInj_base phaseInj_zero
  phaseInj_succ phaseFold constIso famDesc famInj_famDesc sumIso sumInl sumInr sumDesc sumInl_sumDesc sumInr_sumDesc
  iterate_uniformity_iso)
open Paper.WithCaseBind.BitQuery (signature)
open Paper.WithAdministrativeReturns.WithGuardedTablePacking.BitLoop (State)
open Paper.WithCaseReturns.BinaryFold (JoinedStep phase_fold_uniform)
open CfgEta.TypeCategory (seqValueBranches)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.Tables

set_option backward.isDefEq.respectTransparency false

local notation "S" => JoinedStep (τ := Ty Empty) (Φ := signature.Instr) false
local notation "F" => Paper.Extension.Singleton.projection S
local notation "X" => ofType (Φ := signature.Instr)

variable {N K : Nat}

private theorem injArr_eq : ∀ (n : Nat) (i : Fin (n + 1)),
    injArr n i = phaseInj (Φ := signature.Instr) State n i
  | 0, i => by rw [Fin.eq_zero i, injArr_base, phaseInj_base]
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [injArr_zero, phaseInj_zero]
      rfl
    · rw [injArr_succ, phaseInj_succ, injArr_eq n]
      rfl

private noncomputable def statesDesc (n : Nat) {T : Ty Empty} (legs : Fin (n + 1) → (X State ⟶ X T)) :
    X (States n) ⟶ X T :=
  (constIso State n).inv ≫ famDesc n (fun _ => State) legs

private theorem inj_statesDesc (n : Nat) {T : Ty Empty} (legs : Fin (n + 1) → (X State ⟶ X T))
    (i : Fin (n + 1)) : injArr n i ≫ statesDesc n legs = legs i := by
  rw [injArr_eq]
  simp only [phaseInj, statesDesc, Category.assoc, Iso.hom_inv_id_assoc, famInj_famDesc]

local notation "Copies" K => Silmaril.coprod (States K) (States K)

private noncomputable def copyInj : Fin (K + 1) ⊕ Fin (K + 1) → (X State ⟶ X (Copies K))
  | .inl j => injArr K j ≫ sumInl (States K) (States K)
  | .inr j => injArr K j ≫ sumInr (States K) (States K)

private theorem copy_ext {T : Paper.TypeCategory (τ := Ty Empty) signature.Instr} {f g : X (Copies K) ⟶ T}
    (h : ∀ j, copyInj j ≫ f = copyInj j ≫ g) : f = g := by
  rw [← cancel_epi (sumIso (Φ := signature.Instr) (States K) (States K)).inv]
  apply coprod.hom_ext
  · apply inj_ext K
    intro j
    simpa only [copyInj, sumInl, Category.assoc] using h (.inl j)
  · apply inj_ext K
    intro j
    simpa only [copyInj, sumInr, Category.assoc] using h (.inr j)

variable (e : Fin (N + 1) ≃ (Fin (K + 1) ⊕ Fin (K + 1)))

private noncomputable def fromCopies : X (Copies K) ⟶ X (States N) :=
  sumDesc (statesDesc K (fun j => injArr N (e.symm (.inl j))))
    (statesDesc K (fun j => injArr N (e.symm (.inr j))))

private theorem copy_from (j : Fin (K + 1) ⊕ Fin (K + 1)) :
    copyInj j ≫ fromCopies e = injArr N (e.symm j) := by
  cases j with
  | inl j => rw [copyInj, Category.assoc, fromCopies, sumInl_sumDesc, inj_statesDesc]
  | inr j => rw [copyInj, Category.assoc, fromCopies, sumInr_sumDesc, inj_statesDesc]

private noncomputable def copyIso : X (States N) ≅ X (Copies K) where
  hom := statesDesc N (fun i => copyInj (e i))
  inv := fromCopies e
  hom_inv_id := by
    apply inj_ext N
    intro i
    rw [← Category.assoc, inj_statesDesc, copy_from, Equiv.symm_apply_apply, Category.comp_id]
  inv_hom_id := by
    apply copy_ext
    intro j
    rw [← Category.assoc, copy_from, inj_statesDesc, Equiv.apply_symm_apply, Category.comp_id]

private theorem inj_copyIso (i : Fin (N + 1)) :
    injArr N i ≫ (copyIso e).hom = copyInj (e i) :=
  inj_statesDesc _ _ i

private theorem inj_copyFold (j : Fin (K + 1) ⊕ Fin (K + 1)) :
    copyInj j ≫ phaseFold (States K) 1 = injArr K (j.elim id id) := by
  cases j with
  | inl j =>
    change (injArr K j ≫ sumInl (States K) (States K)) ≫ sumDesc (𝟙 _) (𝟙 _) = injArr K j
    rw [Category.assoc, sumInl_sumDesc, Category.comp_id]
  | inr j =>
    change (injArr K j ≫ sumInr (States K) (States K)) ≫ sumDesc (𝟙 _) (𝟙 _) = injArr K j
    rw [Category.assoc, sumInr_sumDesc, Category.comp_id]

/-- The written class map is reassociation and forgetting the copy. -/
private theorem copyIso_fold (ρ : Fin (N + 1) → Fin (K + 1)) (spec : ∀ i, (e i).elim id id = ρ i) :
    (copyIso e).hom ≫ phaseFold (States K) 1 = classFold State ρ := by
  apply inj_ext N
  intro i
  rw [← Category.assoc, inj_copyIso, inj_copyFold, spec, class_inj]

private theorem copy_uniform (ρ : Fin (N + 1) → Fin (K + 1)) (spec : ∀ i, (e i).elim id id = ρ i)
    (f : X (States N) ⟶ X Bit ⨿ X (States N)) (g : X (States K) ⟶ X Bit ⨿ X (States K))
    (square : f ≫ coprod.map (𝟙 _) (classFold State ρ) = classFold State ρ ≫ g) :
    (F).map (iterate f) = (F).map (classFold State ρ ≫ iterate g) := by
  let iso := copyIso e
  let h := phaseFold (Φ := signature.Instr) (States K) 1
  let conj := iso.inv ≫ f ≫ coprod.map (𝟙 _) iso.hom
  have fold : iso.hom ≫ h = classFold State ρ := copyIso_fold e ρ spec
  have fold_inv : iso.inv ≫ classFold State ρ = h := by rw [← fold, Iso.inv_hom_id_assoc]
  have square' : conj ≫ coprod.map (𝟙 _) h = h ≫ g := by
    calc
      _ = iso.inv ≫ (f ≫ coprod.map (𝟙 _) (classFold State ρ)) := by
        simp only [conj, Category.assoc, coprod.map_map, Category.id_comp, fold]
      _ = _ := by rw [square, ← Category.assoc, fold_inv]
  have loops := phase_fold_uniform false conj g square'
  rw [iterate_uniformity_iso iso f, (F).map_comp]
  change (F).map iso.hom ≫ (F).map (iterate conj) = _
  rw [loops, ← (F).map_comp, ← Category.assoc, fold]

private theorem rename_act (ρ : Fin (N + 1) → Fin (K + 1)) (leaf : NLeaf N) (b : Bool) :
    (leaf.rename ρ).toAct b = (leaf.toAct b).map ρ := by
  cases leaf <;> rfl

theorem replay_proof {source : NTable N} {target : NTable K}
    {ρ : Fin (N + 1) → Fin (K + 1)} (cert : source.TwoCopy target ρ) :
    WithGuardedTablePacking.Eqv false [Bit] source.source target.source [Bit] := by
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
  have replay := (Paper.Extension.Singleton.ofRegion_eq_iff S hs ht).1 underEntry
  exact source.source_eqv_entered.trans ((replay.mapSeed
    (fun h => .inl (.inl (.inl (.inl (.inl h)))))).trans target.source_eqv_entered.symm)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.TwoCopy
