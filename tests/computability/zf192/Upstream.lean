module

import ZF192.Statement
import Silmaril.Computability.BusyBeaver.Cryptids.ZF192.Thms

namespace Silmaril.Computability.BusyBeaver.Cryptids.ZF192.UpstreamCheck

example : PalomarZF192History.literalRows = BinaryTape.literalRows := rfl
theorem machine_eq : PalomarZF192.machine = BinaryTape.machine := rfl
theorem trim_eq (l : List Bool) : _root_.BinaryTape.trim l = BinaryTape.trim l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [_root_.BinaryTape.trim_cons, BinaryTape.trim_cons, ih]

def mirror (c : _root_.BinaryTape.Conf) : BinaryTape.Conf := ⟨c.q, c.l, c.r⟩

theorem mirror_step (M : _root_.BinaryTape.TMN) (c : _root_.BinaryTape.Conf) :
    (_root_.BinaryTape.step M c).map mirror = BinaryTape.step M (mirror c) := by
  simp only [_root_.BinaryTape.step, BinaryTape.step, mirror]
  cases M c.q (c.r.headD false) with
  | none => rfl
  | some row =>
    obtain ⟨w, d, q⟩ := row
    cases d <;>
      simp only [Option.map_some, mirror, _root_.BinaryTape.zl, _root_.BinaryTape.zc,
        BinaryTape.zl, BinaryTape.zc, trim_eq]

theorem mirror_run (M : _root_.BinaryTape.TMN) (n : Nat) (c : _root_.BinaryTape.Conf) :
    (_root_.BinaryTape.run M n c).map mirror = BinaryTape.run M n (mirror c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [_root_.BinaryTape.run, BinaryTape.run, ← mirror_step]
    cases _root_.BinaryTape.step M c with
    | none => rfl
    | some next => exact ih next

theorem actual_prefix (n : Nat) :
    (table.toPhysicalMachine.runFrom n physicalStart).map encode =
      (_root_.BinaryTape.run PalomarZF192.machine n (_root_.BinaryTape.zc 0 [] [])).map mirror := by
  rw [mirror_run, machine_eq, run_matches, encode_physicalStart]
  rfl

theorem actual_halts_iff :
    _root_.BinaryTape.Halts PalomarZF192.machine (_root_.BinaryTape.zc 0 [] []) ↔
      ∃ n, table.toMachine.FirstHalt n := by
  rw [← halts_iff_exists_firstHalt, ← machine_eq]
  have hblank : mirror (_root_.BinaryTape.zc 0 [] []) = BinaryTape.zc 0 [] [] := rfl
  constructor
  · rintro ⟨c, ⟨n, hn⟩, hs⟩
    exact ⟨mirror c, ⟨n, by rw [← hblank, ← mirror_run, hn]; rfl⟩,
      by rw [← mirror_step, hs]; rfl⟩
  · rintro ⟨p, ⟨n, hn⟩, hs⟩
    rw [← hblank, ← mirror_run] at hn
    cases h : _root_.BinaryTape.run PalomarZF192.machine n (_root_.BinaryTape.zc 0 [] []) with
    | none => simp [h] at hn
    | some c =>
      have hp : mirror c = p := by simpa only [h, Option.map_some, Option.some.injEq] using hn
      have hstop : (_root_.BinaryTape.step PalomarZF192.machine c).map mirror = none := by
        rwa [mirror_step, hp]
      exact ⟨c, ⟨n, h⟩, Option.map_eq_none_iff.mp hstop⟩

#print axioms actual_prefix
#print axioms actual_halts_iff
end Silmaril.Computability.BusyBeaver.Cryptids.ZF192.UpstreamCheck
