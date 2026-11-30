module

public import Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates.Generated
import Silmaril.Proofs.Compiler.C.PureSpec.DiagnosticPredicates

public section

namespace Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates

theorem fatal_checked : isFatalErrorContract.Checked isFatalErrorBody :=
  Proofs.Compiler.C.PureSpec.DiagnosticPredicates.fatal_checked

theorem allowed_checked : allowedOpContract.Checked allowedOpBody :=
  Proofs.Compiler.C.PureSpec.DiagnosticPredicates.allowed_checked

end Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates
