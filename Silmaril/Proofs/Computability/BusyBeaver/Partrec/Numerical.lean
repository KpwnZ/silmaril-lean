module

public import Silmaril.Computability.BusyBeaver.Partrec.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Partrec.Recursion
import Silmaril.Proofs.Computability.BusyBeaver.Partrec.Search

public section

namespace Silmaril.Computability.BusyBeaver.PartrecCompiler.Source.Proofs

open Turing.ToPartrec

private theorem branch_eval (test yes no : Code) (xs : List Nat) (t : Nat)
    (h : test.eval xs = Part.some [t]) :
    (branch test yes no).eval xs = if t = 0 then no.eval xs else yes.eval xs := by
  cases t with
  | zero =>
    simp only [branch, eval_comp, eval_cons, h, Part.bind_some, List.headI_cons,
      Code.id_eval, Part.pure_eq_some, eval_case_zero]
    rfl
  | succ t =>
    simp only [branch, eval_comp, eval_cons, h, Part.bind_some, List.headI_cons,
      Code.id_eval, Part.pure_eq_some, eval_case_succ, Code.tail_eval, List.tail_cons,
      Nat.succ_ne_zero, ite_false]

@[simp] theorem pair_eval (a b : Nat) : pair.eval [a, b] = Part.some [Nat.pair a b] := by
  have h : (call sub [get 1, get 0]).eval [a, b] = Part.some [b - a] := by
    simp [call, pack, eval_comp, eval_cons, -Code.comp_eval, -Code.cons_eval]
  unfold pair
  rw [branch_eval _ _ _ _ _ h, Nat.pair]
  by_cases hlt : a < b
  · have hn : b - a ≠ 0 := by omega
    simp [hlt, hn, call, pack, eval_comp, eval_cons, -Code.comp_eval, -Code.cons_eval]
  · have he : b - a = 0 := by omega
    simp [hlt, he, call, pack, eval_comp, eval_cons, -Code.comp_eval, -Code.cons_eval]

@[simp] theorem sqrt_eval (n : Nat) : sqrt.eval [n] = Part.some [n.sqrt] := by
  unfold sqrt
  have hstep (i : Nat) :
      squareTest.eval [i, n] = (Part.some (n + 1 - (i + 1) * (i + 1))).map (fun x => [x]) := by
    simp [squareTest, call, pack, eval_comp, eval_cons, -Code.comp_eval, -Code.cons_eval]
  rw [rfind_eval _ _ _ hstep]
  have hs : n.sqrt ∈ Nat.rfind (fun i =>
      (Part.some (n + 1 - (i + 1) * (i + 1))).map (fun x => decide (x = 0))) := by
    apply Nat.mem_rfind.mpr
    simp only [Part.map_some, Part.mem_some_iff, true_eq_decide_iff, false_eq_decide_iff]
    constructor
    · exact Nat.sub_eq_zero_iff_le.mpr (Nat.sqrt_lt.mp (Nat.lt_succ_self n.sqrt))
    · intro i hi
      have h := Nat.le_sqrt.mp (by omega : i + 1 ≤ n.sqrt)
      exact fun e => Nat.not_succ_le_self n ((Nat.sub_eq_zero_iff_le.mp e).trans h)
  rw [Part.eq_some_iff.mpr hs, Part.map_some]

@[simp] theorem unpair_eval (n : Nat) :
    unpair.eval [n] = Part.some [n.unpair.1, n.unpair.2] := by
  let finish := branch (call sub [get 1, get 0])
    (pack [get 0, get 1]) (pack [get 1, call sub [get 0, get 1]])
  have go (r s : Nat) :
      finish.eval [r, s] = Part.some (if r < s then [r, s] else [s, r - s]) := by
    have ht : (call sub [get 1, get 0]).eval [r, s] = Part.some [s - r] := by
      simp [call, pack, eval_comp, eval_cons, -Code.comp_eval, -Code.cons_eval]
    unfold finish
    rw [branch_eval _ _ _ _ _ ht]
    by_cases hlt : r < s
    · have hn : s - r ≠ 0 := by omega
      simp [hlt, hn, pack, eval_cons, -Code.cons_eval]
    · have he : s - r = 0 := by omega
      simp [hlt, he, call, pack, eval_comp, eval_cons, -Code.comp_eval, -Code.cons_eval]
  change ((call finish [call sub [get 0, call mul [get 1, get 1]], get 1]).comp
    (pack [get 0, sqrt])).eval [n] = _
  simp [call, pack, eval_comp, eval_cons, go, -Code.comp_eval, -Code.cons_eval]
  dsimp only [Nat.unpair]
  by_cases h : n - n.sqrt * n.sqrt < n.sqrt <;> simp [h]

theorem lower_eval (c : Nat.Partrec.Code) (n : Nat) :
    (lower c).eval [n] = (c.eval n).map (fun x => [x]) := by
  induction c generalizing n with
  | zero =>
    simp only [lower, eval_comp, Code.tail_eval, Code.zero'_eval, List.tail_cons,
      Part.pure_eq_some, Part.bind_some, Nat.Partrec.Code.eval]
    change Part.some [0] = Part.map (fun x => [x]) (Part.some 0)
    rfl
  | succ => rfl
  | left => simp [lower, eval_comp, Nat.Partrec.Code.eval, -Code.comp_eval]
  | right => simp [lower, eval_comp, Nat.Partrec.Code.eval, -Code.comp_eval]
  | pair f g ihf ihg =>
    simp [lower, call, pack, eval_comp, eval_cons, ihf, ihg, -Code.comp_eval, -Code.cons_eval,
      Nat.Partrec.Code.eval, Seq.seq, Part.bind_some_eq_map, Part.bind_assoc, Part.map_map]
    rfl
  | comp f g ihf ihg =>
    simp [lower, eval_comp, ihf, ihg, -Code.comp_eval, Nat.Partrec.Code.eval]
    exact (Part.map_bind _ _ _).symm
  | prec f g ihf ihg =>
    let a := n.unpair.1
    have hs (i value : Nat) : (recursionStep (lower g)).eval [i, value, a] =
        (g.eval (Nat.pair a (Nat.pair i value))).map (fun x => [x]) := by
      simp [recursionStep, call, pack, eval_comp, eval_cons, ihg, -Code.comp_eval, -Code.cons_eval]
    have hr := recurse_eval (lower f) (recursionStep (lower g)) a n.unpair.2 (f.eval a)
      (fun i v => g.eval (Nat.pair a (Nat.pair i v))) (ihf a) hs
    simpa [lower, call, pack, eval_comp, eval_cons, -Code.comp_eval, -Code.cons_eval,
      Nat.Partrec.Code.eval, Nat.unpaired, Part.bind_eq_bind, a] using hr
  | rfind' f ih =>
    let a := n.unpair.1
    let m := n.unpair.2
    have htest (i : Nat) :
        (searchTest (lower f)).eval (i :: [a, m]) =
        (f.eval (Nat.pair a (i + m))).map (fun x => [x]) := by
      simp [searchTest, call, pack, eval_comp, eval_cons, ih, -Code.comp_eval, -Code.cons_eval]
    have hr := rfind_eval (searchTest (lower f)) [a, m] _ htest
    simp [lower, search, call, pack, eval_comp, eval_cons, hr, -Code.comp_eval, -Code.cons_eval,
      Nat.Partrec.Code.eval, Nat.unpaired, Part.bind_some_eq_map, Part.map_map, a, m]
    rfl

end Silmaril.Computability.BusyBeaver.PartrecCompiler.Source.Proofs
