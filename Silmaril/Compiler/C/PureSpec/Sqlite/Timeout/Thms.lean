module

public import Silmaril.Compiler.C.PureSpec.Sqlite.Timeout.Generated
import Silmaril.Proofs.Compiler.C.PureSpec.Timeout

@[expose] public section

namespace Silmaril.Compiler.C.PureSpec.Sqlite.Timeout

/-- Argument order follows the full source prototype. -/
def arguments {Pointer : Type} (db : Pointer) (ms flags : BitVec 32) :
    Arguments Pointer (sqlite3_setlk_timeoutContract.formals.map (·.type)) :=
  .cons db (.cons ms (.cons flags .nil))

theorem checked : sqlite3_setlk_timeoutContract.Checked sqlite3_setlk_timeoutBody :=
  Proofs.Compiler.C.PureSpec.Timeout.checked

theorem denotes_iff {Pointer Frame : Type}
    (args : Arguments Pointer (sqlite3_setlk_timeoutContract.formals.map (·.type)))
    (before after : Frame) (value : Int) :
    sqlite3_setlk_timeoutBody.denotes args before value after ↔
      sqlite3_setlk_timeoutContract.denotes args before value after :=
  Proofs.Compiler.C.PureSpec.Timeout.denotes_iff args before after value

end Silmaril.Compiler.C.PureSpec.Sqlite.Timeout
