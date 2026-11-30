module

public import Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteDiagnosticPredicates.Execution

public section

namespace Silmaril.Elf.Corpus.SqliteDiagnosticPredicates

open Silmaril.Elf.Corpus.SqliteDiagnosticB (Correct)

theorem fatalGcc_validates : Correct fatalGccObject (fun _ => True) fatalEval 8 :=
  Proofs.Elf.Corpus.SqliteDiagnosticPredicates.fatalGcc_validates

theorem fatalClang_validates : Correct fatalClangObject (fun _ => True) fatalEval 9 :=
  Proofs.Elf.Corpus.SqliteDiagnosticPredicates.fatalClang_validates

theorem allowedGcc_validates : Correct allowedGccObject (fun _ => True) allowedEval 14 :=
  Proofs.Elf.Corpus.SqliteDiagnosticPredicates.allowedGcc_validates

theorem allowedClang_validates : Correct allowedClangObject (fun _ => True) allowedEval 15 :=
  Proofs.Elf.Corpus.SqliteDiagnosticPredicates.allowedClang_validates

end Silmaril.Elf.Corpus.SqliteDiagnosticPredicates
