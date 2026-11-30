module

public import Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates.Generated
import Silmaril.Proofs.Compiler.C.PureSpec.DiagnosticPredicates

public section

namespace Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates

theorem fatal_checked : isFatalErrorContract.Checked isFatalErrorBody :=
  Proofs.Compiler.C.PureSpec.DiagnosticPredicates.fatal_checked

theorem allowed_checked : allowedOpContract.Checked allowedOpBody :=
  Proofs.Compiler.C.PureSpec.DiagnosticPredicates.allowed_checked

theorem mask_tokens (op : Int) : allowedOp op = 1 ↔
    op = 45 ∨ op = 50 ∨ op = 51 ∨ op = 54 ∨ op = 55 ∨ op = 56 ∨ op = 57 ∨ op = 58 :=
  Proofs.Compiler.C.PureSpec.DiagnosticPredicates.mask_tokens op

theorem mask_checked : operatorMaskContract.Checked operatorMaskBody :=
  Proofs.Compiler.C.PureSpec.DiagnosticPredicates.mask_checked

theorem clz_checked : countLeadingZerosContract.Checked countLeadingZerosBody :=
  Proofs.Compiler.C.PureSpec.DiagnosticPredicates.clz_checked

end Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates
