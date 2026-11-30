module

public import Silmaril.Compiler.C.PureSpec.Sqlite.Timeout.Generated

public section

namespace Silmaril.Proofs.Compiler.C.PureSpec.Timeout

open Silmaril.Compiler.C.PureSpec
open Silmaril.Compiler.C.PureSpec.Sqlite.Timeout

private theorem run_eq {Pointer : Type} (db : Pointer) (ms flags : BitVec 32) :
    Sqlite.Timeout.Body.run
      (.cons db (.cons ms (.cons flags .nil)) : Arguments Pointer [.sqlite3Ptr, .i32, .i32])
      sqlite3_setlk_timeoutBody =
      .ok (sqlite3_setlk_timeout ms.toInt) := by
  have inRange : Scalar.i32.inRange ms.toInt = true :=
    decide_eq_true ⟨BitVec.le_toInt ms, BitVec.toInt_lt⟩
  have negOne : Scalar.i32.inRange (-1) = true := rfl
  have projection :
      (Arguments.cons db (.cons ms (.cons flags .nil)) :
        Arguments Pointer [.sqlite3Ptr, .i32, .i32]).integers = [ms.toInt, flags.toInt] := rfl
  by_cases below : ms.toInt < -1 <;>
    simp [sqlite3_setlk_timeoutBody, Sqlite.Timeout.Body.run, Sqlite.Timeout.Body.toScalar,
      Silmaril.Compiler.C.PureSpec.Body.run, projection,
      Expr.eval, Comparison.test, sqlite3_setlk_timeout, inRange, negOne, below,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem checked : sqlite3_setlk_timeoutContract.Checked sqlite3_setlk_timeoutBody where
  evaluates
    | .cons db (.cons ms (.cons flags .nil)) => run_eq db ms flags
  outputInRange
    | .cons _ (.cons ms (.cons _ .nil)) => by
      change Scalar.i32.inRange (sqlite3_setlk_timeout ms.toInt) = true
      unfold sqlite3_setlk_timeout
      split <;> decide

theorem denotes_iff {Pointer Frame : Type}
    (args : Arguments Pointer (sqlite3_setlk_timeoutContract.formals.map (·.type)))
    (before after : Frame) (value : Int) :
    sqlite3_setlk_timeoutBody.denotes args before value after ↔
      sqlite3_setlk_timeoutContract.denotes args before value after := by
  simp only [Sqlite.Timeout.Body.denotes, Sqlite.Timeout.Contract.denotes,
    checked.evaluates args, Except.ok.injEq, eq_comm (a := sqlite3_setlk_timeoutContract.result args)]

end Silmaril.Proofs.Compiler.C.PureSpec.Timeout
