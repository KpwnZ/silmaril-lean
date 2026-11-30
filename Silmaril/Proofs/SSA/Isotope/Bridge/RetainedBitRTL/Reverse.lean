module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Defs

public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Proofs

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles (Table)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees (Program Transfer History push)

variable {K m n : Nat}

private theorem history_mem (n : Nat) (h : History n) : h ∈ histories n := by
  induction n with
  | zero =>
    have unique : h = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [histories, unique]
  | succ n ih =>
    let tail : History n := fun i => h i.succ
    have reconstruct : push tail (h 0) = h := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have mem := ih tail
    rw [← reconstruct]
    cases h 0 with
    | false => exact List.mem_append_left _ (List.mem_map_of_mem mem)
    | true => exact List.mem_append_right _ (List.mem_map_of_mem mem)

private theorem check_histories (n : Nat) (p : History n → Prop) [DecidablePred p] :
    (histories n).all (fun h => decide (p h)) = true ↔ ∀ h, p h := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h x => h x (history_mem n x), fun h x _ => h x⟩

private theorem label_forward (j : Label K m) (b : Bool) :
    transferLabel (forward j b) = j := by
  cases j <;> rfl

private theorem read_target (a : History (n+1) → Transfer K m) (j : Label K m) :
    readTarget? a = some j ↔ a = fun h => forward j (h 0) := by
  unfold readTarget?
  dsimp only
  constructor
  · intro found
    split at found
    · rename_i valid
      cases Option.some.inj found
      exact funext ((check_histories _ _).1 valid)
    · contradiction
  · rintro rfl
    simp [label_forward]

private theorem read_program_sound {p : Program K m 0} {r : Row K m}
    (h : Row.readProgram? p = some r) : r.program forward = p := by
  cases p with
  | stop a =>
    cases found : readTarget? a with
    | none => simp [Row.readProgram?, found] at h
    | some j =>
      have eq : Row.jump j = r := by simpa [Row.readProgram?, found] using h
      rw [← eq]
      exact congrArg Program.stop ((read_target a j).1 found).symm
  | ask op query left right =>
    cases left with
    | ask => simp [Row.readProgram?] at h
    | stop l =>
      cases right with
      | ask => simp [Row.readProgram?] at h
      | stop r' =>
        simp only [Row.readProgram?] at h
        split at h
        · rename_i valid
          have q : query = fun h => h 0 := funext ((check_histories _ _).1 valid)
          have admitted : ∃ j k, readTarget? l = some j ∧ readTarget? r' = some k ∧
              r = .ask op j k := by
            cases hl : readTarget? l <;> cases hr : readTarget? r' <;> simp_all
          obtain ⟨j,k,hl,hr,rfl⟩ := admitted
          rw [(read_target _ _).1 hl, (read_target _ _).1 hr, q]
          rfl
        · contradiction

private theorem read_program_written (r : Row K m) :
    Row.readProgram? (r.program forward) = some r := by
  cases r with
  | jump j =>
    simp [Row.program, Row.readProgram?, (read_target _ j).2 rfl]
  | ask op l r =>
    simp [Row.program, Row.readProgram?, (read_target _ l).2 rfl, (read_target _ r).2 rfl]

theorem raise_sound {t : Table K m} {r : TableRTL K m} (h : raise? t = some r) : r.direct = t := by
  unfold raise? at h
  dsimp only at h
  split at h
  · rename_i valid
    cases Option.some.inj h
    cases t with
    | mk start program =>
      unfold TableRTL.direct
      apply congrArg (Table.mk start)
      funext i
      exact read_program_sound (Option.some_get (valid i)).symm
  · contradiction

theorem raise_direct (r : TableRTL K m) : raise? r.direct = some r := by
  have valid (i : Fin (K+1)) : (Row.readProgram? (r.direct.program i)).isSome := by
    simp [TableRTL.direct, read_program_written]
  unfold raise?
  rw [dite_eq_left valid]
  congr
  funext i
  apply Option.some.inj
  rw [Option.some_get]
  exact read_program_written (r.row i)

/-- Reinterpret the existing relays as local RTL rows which forward to the
matching outward position. The true start remains in the original block. -/
private def withRelays (t : TableRTL K m) : TableRTL (K+m) m where
  start := position (.inl t.start)
  row i := match position.symm i with
    | .inr e => .jump (.inr e)
    | .inl j => match t.row j with
      | .jump a => .jump (.inl (position a))
      | .ask op l r => .ask op (.inl (position l)) (.inl (position r))

theorem lower_raises (t : TableRTL K m) : ∃ r, raise? t.lower = some r := by
  have exactRows : (withRelays t).direct = t.lower := by
    unfold TableRTL.direct TableRTL.lower withRelays
    congr
    funext i
    cases whereTo : position.symm i with
    | inr e => simp [whereTo, Row.program, forward]
    | inl j => cases row : t.row j <;> simp [whereTo, row, Row.program, Row.lower, forward]
  exact ⟨withRelays t, exactRows ▸ raise_direct (withRelays t)⟩

end Silmaril.Isotope.Bridge.RetainedBitRTL.Proofs
