module

import Silmaril.Compiler.C.PureSpec.Thms
public import Silmaril.Compiler.C.PureSpec.Sqlite.Generated
import Init.Omega

public section

namespace Silmaril.Proofs.Compiler.C.PureSpec.Sqlite

open Silmaril.Compiler.C.PureSpec Silmaril.Compiler.C.PureSpec.Sqlite
open Silmaril.Compile.C.Sem

theorem threadsafe_checked : sqlite3_threadsafeContract.Checked sqlite3_threadsafeBody where
  evaluates
    | [], _ => rfl
    | _ :: _, impossible => False.elim impossible
  outputInRange
    | [], _ => rfl
    | _ :: _, impossible => False.elim impossible

private theorem julian_eval (x : Int) (hx : Scalar.i64.inRange x = true) :
    validJulianDayBody.run [x] = .ok (validJulianDay x) := by
  have shift : C0.arith .shl 8 true 108096 32 = .ok 464268784828416 := rfl
  have bound : C0.arith .bor 8 true 464268784828416 275971583 = .ok 464269060799999 := rfl
  simp only [validJulianDayBody, Body.run, Expr.eval, List.getElem?_cons_zero, hx, ite_true,
    Comparison.test, validJulianDay, Bind.bind, Except.bind, Pure.pure, Except.pure, shift, bound]
  by_cases lo : 0 ≤ x <;> by_cases hi : x ≤ 464269060799999 <;> simp [lo, hi]

theorem julian_checked : validJulianDayContract.Checked validJulianDayBody where
  evaluates
    | [x], h => julian_eval x h.1
    | [], impossible => False.elim impossible
    | _ :: _ :: _, impossible => False.elim impossible.2
  outputInRange
    | [x], _ => by
      change Scalar.i32.inRange (validJulianDay x) = true
      unfold validJulianDay
      split <;> decide
    | [], impossible => False.elim impossible
    | _ :: _ :: _, impossible => False.elim impossible.2

private theorem signedBounds (x : Int) :
    Scalar.i32.inRange x = true ↔ -2147483648 ≤ x ∧ x < 2147483648 :=
  decide_eq_true_iff

private theorem neg_in_range {x : Int} (hx : Scalar.i32.inRange x = true)
    (neg : ¬ 0 ≤ x) (notMin : x ≠ -2147483648) : Scalar.i32.inRange (-x) = true := by
  rw [signedBounds] at hx ⊢
  omega

private theorem abs_eval (x : Int) (hx : Scalar.i32.inRange x = true) :
    sqlite3AbsInt32Body.run [x] = .ok (sqlite3AbsInt32 x) := by
  have minCast : Scalar.i32.wrap 2147483648 = -2147483648 := rfl
  by_cases pos : 0 ≤ x
  · simp [sqlite3AbsInt32Body, Body.run, Expr.eval, Comparison.test, hx, sqlite3AbsInt32, pos,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  · by_cases min : x = -2147483648
    · subst x
      rfl
    · simp [sqlite3AbsInt32Body, Body.run, Expr.eval, Comparison.test, hx, sqlite3AbsInt32, pos,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, minCast, min, neg_in_range hx pos min]

theorem abs_checked : sqlite3AbsInt32Contract.Checked sqlite3AbsInt32Body where
  evaluates
    | [x], h => abs_eval x h.1
    | [], impossible => False.elim impossible
    | _ :: _ :: _, impossible => False.elim impossible.2
  outputInRange
    | [x], h => by
      change Scalar.i32.inRange (sqlite3AbsInt32 x) = true
      unfold sqlite3AbsInt32
      split
      · exact h.1
      next neg =>
        split
        · decide
        next notMin => exact neg_in_range h.1 neg notMin
    | [], impossible => False.elim impossible
    | _ :: _ :: _, impossible => False.elim impossible.2

end Silmaril.Proofs.Compiler.C.PureSpec.Sqlite
