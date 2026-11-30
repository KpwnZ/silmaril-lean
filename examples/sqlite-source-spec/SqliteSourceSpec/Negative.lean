module

public import Silmaril.Compiler.C.PureSpec.Sqlite.Thms

@[expose] public section

namespace SqliteSourceSpec

open Silmaril.Compiler.C.PureSpec Silmaril.Compiler.C.PureSpec.Sqlite

def unguardedNegation : Body [.i32] .i32 :=
  .ret (.neg32 (.arg 0 (by decide)))

/-- The proposed replacement has a well-typed C AST but stops on INT_MIN. -/
theorem unguarded_rejected : ¬ sqlite3AbsInt32Contract.Checked unguardedNegation := by
  intro checked
  have run := checked.evaluates [-2147483648] ⟨rfl, trivial⟩
  change Except.error _ = Except.ok _ at run
  cases run

theorem wrong_arity_excluded : ¬ validJulianDayContract.domain [] := fun impossible => impossible

end SqliteSourceSpec
