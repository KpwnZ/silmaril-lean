module

public import Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates.Generated
import Init.Omega

public section

namespace Silmaril.Proofs.Compiler.C.PureSpec.DiagnosticPredicates

open Silmaril.Compiler.C.PureSpec Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates

private theorem fatal_eval (x : Int) (hx : Scalar.i32.inRange x = true) :
    isFatalErrorBody.run [x] = .ok (isFatalError x) := by
  simp only [isFatalErrorBody, Body.run, Expr.eval, List.getElem?_cons_zero,
    hx, ite_true, Comparison.test, Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases h0 : x = 0 <;> by_cases h5 : x = 5 <;> by_cases h6 : x = 6 <;>
    simp [isFatalError, h0, h5, h6]

private theorem allowed_eval (x : Int) (hx : Scalar.i32.inRange x = true) :
    allowedOpBody.run [x] = .ok (allowedOp x) := by
  simp only [allowedOpBody, Body.run, Expr.eval, List.getElem?_cons_zero,
    hx, ite_true, Comparison.test, Bind.bind, Except.bind, Pure.pure, Except.pure]
  by_cases hi : 58 < x <;> by_cases mid : 54 ≤ x <;>
    by_cases h50 : x = 50 <;> by_cases h51 : x = 51 <;> by_cases h45 : x = 45 <;>
    simp [allowedOp, hi, mid, h50, h51, h45]

theorem fatal_checked : isFatalErrorContract.Checked isFatalErrorBody where
  evaluates
    | [x], h => fatal_eval x h.1
    | [], impossible => False.elim impossible
    | _ :: _ :: _, impossible => False.elim impossible.2
  outputInRange
    | [x], _ => by
      change Scalar.i32.inRange (isFatalError x) = true
      unfold isFatalError
      split <;> decide
    | [], impossible => False.elim impossible
    | _ :: _ :: _, impossible => False.elim impossible.2

theorem allowed_checked : allowedOpContract.Checked allowedOpBody where
  evaluates
    | [x], h => allowed_eval x h.1
    | [], impossible => False.elim impossible
    | _ :: _ :: _, impossible => False.elim impossible.2
  outputInRange
    | [x], _ => by
      change Scalar.i32.inRange (allowedOp x) = true
      unfold allowedOp
      split
      · decide
      · split
        · decide
        · split <;> decide
    | [], impossible => False.elim impossible
    | _ :: _ :: _, impossible => False.elim impossible.2


theorem mask_tokens (op : Int) : allowedOp op = 1 ↔
    op = 45 ∨ op = 50 ∨ op = 51 ∨ op = 54 ∨ op = 55 ∨ op = 56 ∨ op = 57 ∨ op = 58 := by
  constructor
  · intro allowed
    unfold allowedOp at allowed
    split at allowed
    · contradiction
    · split at allowed
      · omega
      · split at allowed <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem mask_defined (op : Int) (allowed : allowedOp op = 1) :
    operatorMaskBody.run [op] = .ok (operatorMask op) ∧
      Scalar.u16.inRange (operatorMask op) = true := by
  rcases (mask_tokens op).mp allowed with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨rfl, rfl⟩

theorem mask_checked : operatorMaskContract.Checked operatorMaskBody where
  evaluates
    | [op], h => (mask_defined op h.2).1
    | [], impossible => False.elim impossible.1
    | _ :: _ :: _, impossible => False.elim impossible.1.2
  outputInRange
    | [op], h => (mask_defined op h.2).2
    | [], impossible => False.elim impossible.1
    | _ :: _ :: _, impossible => False.elim impossible.1.2

theorem clz_checked : countLeadingZerosContract.Checked countLeadingZerosBody where
  evaluates
    | [m], h => by
      have fits := h.1.1
      have nonzero := h.2
      change Scalar.u64.inRange m = true at fits
      change m ≠ 0 at nonzero
      simp [countLeadingZerosBody, Body.run, Expr.eval, fits, nonzero,
        countLeadingZerosContract, countLeadingZeros, Bind.bind, Except.bind, Pure.pure, Except.pure]
    | [], impossible => False.elim impossible.1
    | _ :: _ :: _, impossible => False.elim impossible.1.2
  outputInRange
    | [m], _ => by
      change decide (-2147483648 ≤ Int.ofNat (63 - Nat.log2 m.toNat) ∧
        Int.ofNat (63 - Nat.log2 m.toNat) < 2147483648) = true
      have upper : Int.ofNat (63 - Nat.log2 m.toNat) ≤ 63 :=
        Int.ofNat_le.mpr (Nat.sub_le _ _)
      exact decide_eq_true ⟨le_trans (by decide : (-2147483648 : Int) ≤ 0) (Int.natCast_nonneg _),
        lt_of_le_of_lt upper (by decide)⟩
    | [], impossible => False.elim impossible.1
    | _ :: _ :: _, impossible => False.elim impossible.1.2

end Silmaril.Proofs.Compiler.C.PureSpec.DiagnosticPredicates
