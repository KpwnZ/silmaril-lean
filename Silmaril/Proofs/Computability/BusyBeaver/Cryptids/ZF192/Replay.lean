module

public import Silmaril.Computability.BusyBeaver.Cryptids.ZF192.Defs
import Silmaril.Computability.BusyBeaver.Thms
import Silmaril.Computability.BusyBeaver.Cryptids.Thms
import all Init.Data.Repr

public section

namespace Silmaril.Computability.BusyBeaver.Cryptids.ZF192.Proofs

open Turing

section Render
attribute [local cbv_eval] String.intercalate_cons_cons String.intercalate_singleton Nat.repr.eq_def

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
set_option cbv.maxSteps 500000 in
theorem render_table : table.render 192 = zf192Source := by
  apply String.toList_injective
  simp only [IndexedTable.render, String.toList_join, List.flatMap_map,
    String.toList_append, String.toList_intercalate]
  cbv

end Render

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem transition_matches (q : Fin 192) (a : Fin 2) :
    (table.toPhysicalMachine.transition (some q) a).map encodeInstruction =
      BinaryTape.machine q.val (bit a) := by
  have h : ∀ (q : Fin 192) (a : Fin 2),
      (table.toPhysicalMachine.transition (some q) a).map encodeInstruction =
        BinaryTape.machine q.val (bit a) := by decide +kernel
  exact h q a

set_option maxRecDepth 16384 in
private theorem source_total (q : Fin 192) (b : Bool) :
    (BinaryTape.machine q.val b).isSome = true := by
  have h : ∀ (q : Fin 192) (b : Bool), (BinaryTape.machine q.val b).isSome = true := by
    decide +kernel
  exact h q b

private theorem physical_total (q : Fin 192) (a : Fin 2) :
    ∃ i, table.toPhysicalMachine.transition (some q) a = some i := by
  cases h : table.toPhysicalMachine.transition (some q) a with
  | none =>
    have ht := congrArg Option.isSome (transition_matches q a)
    simp [h, source_total] at ht
  | some i => exact ⟨i, rfl⟩

private theorem encodeSide_cons (side : ListBlank (Fin 2)) (a : Fin 2) :
    encodeSide (side.cons a) = BinaryTape.trim (bit a :: encodeSide side) := by
  induction side using ListBlank.induction_on with
  | h l =>
    rw [ListBlank.cons_mk]
    exact (BinaryTape.trim_cons_trim _ _).symm

private theorem encodeSide_head (side : ListBlank (Fin 2)) :
    (encodeSide side).headD false = bit side.head := by
  induction side using ListBlank.induction_on with
  | h l =>
    change (BinaryTape.trim (l.map bit)).headD false = bit l.headI
    rw [BinaryTape.headD_trim]
    cases l <;> rfl

private theorem encodeSide_tail (side : ListBlank (Fin 2)) :
    BinaryTape.trim (encodeSide side).tail = encodeSide side.tail := by
  induction side using ListBlank.induction_on with
  | h l =>
    rw [ListBlank.tail_mk]
    change BinaryTape.trim (BinaryTape.trim (l.map bit)).tail = BinaryTape.trim (l.tail.map bit)
    rw [BinaryTape.tail_trim, List.map_tail]

private theorem encode_read (t : Tape (Fin 2)) :
    (encodeSide t.right₀).headD false = bit t.head := by
  rw [encodeSide_head, Tape.right₀, ListBlank.head_cons]

private theorem encode_right (c : Config (Option (Fin 192)) (Fin 2)) (w : Fin 2)
    (q : Option (Fin 192)) :
    encode ⟨q, c.head + 1, (c.tape.write w).move .right⟩ =
      BinaryTape.zc (stateLabel q) (bit w :: (encode c).l) (encode c).r.tail := by
  obtain ⟨_, _, head, left, right⟩ := c
  simp only [encode, Tape.write, Tape.move, Tape.right₀, ListBlank.cons_head_tail,
    BinaryTape.zc]
  rw [encodeSide_tail, ListBlank.tail_cons, encodeSide_cons]

private theorem encode_left (c : Config (Option (Fin 192)) (Fin 2)) (w : Fin 2)
    (q : Option (Fin 192)) :
    encode ⟨q, c.head - 1, (c.tape.write w).move .left⟩ =
      BinaryTape.zl (stateLabel q) (encode c).l (bit w :: (encode c).r.tail) := by
  obtain ⟨_, _, head, left, right⟩ := c
  simp only [encode, Tape.write, Tape.move, Tape.right₀, BinaryTape.zl, BinaryTape.zc,
    encodeSide_tail, encodeSide_head]
  rw [← BinaryTape.trim_cons_trim (bit left.head), ← BinaryTape.trim_cons_trim (bit w),
    encodeSide_tail, ListBlank.tail_cons]
  simp only [encodeSide_cons, BinaryTape.trim_cons_trim]

private theorem source_no_row (b : Bool) : BinaryTape.machine 192 b = none := by
  cases b <;> rfl

theorem step_matches (c : Config (Option (Fin 192)) (Fin 2)) :
    (table.toPhysicalMachine.step c).map encode = BinaryTape.step BinaryTape.machine (encode c) := by
  have hrow : (table.toPhysicalMachine.transition c.state c.tape.head).map encodeInstruction =
      BinaryTape.machine (encode c).q ((encode c).r.headD false) := by
    change _ = BinaryTape.machine (stateLabel c.state) ((encodeSide c.tape.right₀).headD false)
    rw [encode_read]
    cases h : c.state with
    | none => exact (source_no_row _).symm
    | some q => exact transition_matches q c.tape.head
  rw [BinaryTape.step, ← hrow, Machine.step]
  cases table.toPhysicalMachine.transition c.state c.tape.head with
  | none => rfl
  | some i =>
    obtain ⟨w, d, q⟩ := i
    cases d
    · exact congrArg some (encode_left c w q)
    · exact congrArg some (encode_right c w q)

set_option maxRecDepth 16384 in
theorem terminal_right (c : Config (Fin 192) (Fin 2)) (hq : c.state = 0) (ha : c.tape.head = 1) :
    table.toPhysicalMachine.step (NamedTable.workingConfig c) =
      some ⟨none, c.head + 1, (c.tape.write 1).move .right⟩ := by
  have h : (table.rows.get 0).get 1 = some ⟨1, .right, none⟩ := by rfl
  simp [Machine.step, NamedTable.workingConfig, IndexedTable.toPhysicalMachine, hq, ha, h]

set_option maxRecDepth 16384 in
theorem terminal_left (c : Config (Fin 192) (Fin 2)) (hq : c.state = 165) (ha : c.tape.head = 0) :
    table.toPhysicalMachine.step (NamedTable.workingConfig c) =
      some ⟨none, c.head - 1, (c.tape.write 0).move .left⟩ := by
  have h : (table.rows.get 165).get 0 = some ⟨0, .left, none⟩ := by rfl
  simp [Machine.step, NamedTable.workingConfig, IndexedTable.toPhysicalMachine, hq, ha, h]

theorem run_matches (n : Nat) (c : Config (Option (Fin 192)) (Fin 2)) :
    (table.toPhysicalMachine.runFrom n c).map encode =
      BinaryTape.run BinaryTape.machine n (encode c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Machine.runFrom_succ, BinaryTape.run, ← step_matches]
    cases table.toPhysicalMachine.step c with
    | none => rfl
    | some next => exact ih next

private theorem working_none (c : Config (Option (Fin 192)) (Fin 2)) :
    working c = none ↔ c.state = none := by
  cases h : c.state <;> simp [working, h]

private theorem physical_step_none (c : Config (Option (Fin 192)) (Fin 2)) :
    table.toPhysicalMachine.step c = none ↔ c.state = none := by
  unfold Machine.step
  cases h : c.state with
  | none => simp [IndexedTable.toPhysicalMachine]
  | some q =>
    obtain ⟨i, hi⟩ := physical_total q c.tape.head
    simp [hi]

private theorem filter_bind_working (r : Option (Config (Option (Fin 192)) (Fin 2))) :
    (r.filter (·.state.isSome)).bind working = r.bind working := by
  cases r with
  | none => rfl
  | some c => cases h : c.state <;> simp [Option.filter, working, h]

private theorem working_step (t : IndexedTable 192 2) (c : Config (Option (Fin 192)) (Fin 2)) :
    (t.toPhysicalMachine.step c).bind working = (working c).bind t.toMachine.step := by
  obtain ⟨q, head, tape⟩ := c
  cases q with
  | none => rfl
  | some q =>
    let c : Config (Fin 192) (Fin 2) := ⟨q, head, tape⟩
    change (t.toPhysicalMachine.step (NamedTable.workingConfig c)).bind working =
      t.toMachine.step c
    rw [← filter_bind_working, ← t.step_eq_filter_physical, Option.bind_map]
    have bind_working (o : Option (Config (Fin 192) (Fin 2))) :
        o.bind (working ∘ NamedTable.workingConfig) = o := by
      cases o <;> rfl
    exact bind_working _

theorem working_run (n : Nat) :
    table.toMachine.runFrom n Machine.initial =
      (table.toPhysicalMachine.runFrom n physicalStart).bind working := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Machine.runFrom_succ_last, Machine.runFrom_succ_last, ih, Option.bind_assoc,
      Option.bind_assoc]
    congr 1
    exact funext fun c => (working_step table c).symm

theorem firstHalt_iff_terminal (n : Nat) :
    table.toMachine.FirstHalt n ↔ ∃ c, table.toPhysicalMachine.runFrom n physicalStart =
      some c ∧ c.state = none := by
  cases n with
  | zero => simp [Machine.FirstHalt, Machine.FirstHaltFrom, physicalStart, NamedTable.workingConfig]
  | succ n =>
    have hw := working_run n
    unfold Machine.FirstHalt Machine.FirstHaltFrom
    rw [Machine.runFrom_succ_last]
    cases hp : table.toPhysicalMachine.runFrom n physicalStart with
    | none => simp [hp] at hw ⊢
              simp [hw]
    | some c =>
      simp only [hp, Option.bind_some] at hw ⊢
      rw [hw]
      cases hc : working c with
      | none =>
        have hnone := (physical_step_none c).mpr ((working_none c).mp hc)
        simp [hnone]
      | some last =>
        have hsome : table.toPhysicalMachine.step c ≠ none := by
          intro h
          simpa [hc] using (working_none c).mpr ((physical_step_none c).mp h)
        cases hstep : table.toPhysicalMachine.step c with
        | none => contradiction
        | some next =>
          have hproject : working next = table.toMachine.step last := by
            simpa only [hstep, hc, Option.bind_some] using working_step table c
          simp [← hproject, working_none]

theorem firstHalt_iff_source_terminal (n : Nat) :
    table.toMachine.FirstHalt n ↔
      ∃ c, BinaryTape.run BinaryTape.machine n (BinaryTape.zc 0 [] []) = some c ∧ c.q = 192 := by
  rw [firstHalt_iff_terminal, ← show encode physicalStart = BinaryTape.zc 0 [] [] from rfl,
    ← run_matches]
  cases table.toPhysicalMachine.runFrom n physicalStart with
  | none => simp
  | some c =>
    cases h : c.state with
    | none => simp [encode, stateLabel, h]
    | some q => simp [encode, stateLabel, h, Nat.ne_of_lt q.isLt]

theorem firstHalt_iff_physical_observation (n : Nat) :
    table.toMachine.FirstHalt n ↔ table.toPhysicalMachine.FirstHaltFrom physicalStart (n + 1) := by
  simp only [firstHalt_iff_terminal, Machine.FirstHaltFrom, physical_step_none]

theorem halts_iff_exists_firstHalt :
    BinaryTape.Halts BinaryTape.machine (BinaryTape.zc 0 [] []) ↔
      ∃ n, table.toMachine.FirstHalt n := by
  unfold BinaryTape.Halts BinaryTape.Reach
  simp only [firstHalt_iff_source_terminal]
  constructor
  · rintro ⟨c, ⟨n, hn⟩, hs⟩
    have h := run_matches n physicalStart
    change _ = BinaryTape.run BinaryTape.machine n (BinaryTape.zc 0 [] []) at h
    rw [hn] at h
    cases hp : table.toPhysicalMachine.runFrom n physicalStart with
    | none => simp [hp] at h
    | some p =>
      have he : encode p = c := by simpa [hp] using h
      have ht : table.toPhysicalMachine.step p = none := by
        rw [← he, ← step_matches] at hs
        exact Option.map_eq_none_iff.mp hs
      exact ⟨n, c, hn, by rw [← he, encode, (physical_step_none p).mp ht]; rfl⟩
  · rintro ⟨n, c, hn, hq⟩
    exact ⟨c, ⟨n, hn⟩, by rw [BinaryTape.step, hq, source_no_row]⟩

end Silmaril.Computability.BusyBeaver.Cryptids.ZF192.Proofs
