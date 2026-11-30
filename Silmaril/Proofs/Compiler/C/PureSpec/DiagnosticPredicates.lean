module

public import Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates.Generated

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

end Silmaril.Proofs.Compiler.C.PureSpec.DiagnosticPredicates
