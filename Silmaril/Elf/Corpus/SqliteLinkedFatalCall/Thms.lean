module

public import Silmaril.Elf.Corpus.SqliteLinkedFatalCall.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteLinkedFatalCall.Execution

public section

namespace Silmaril.Elf.Corpus.SqliteLinkedFatalCall

open Silmaril.Elf.Corpus.SqliteDiagnosticPredicates (fatalEval)
open Silmaril.X86 (MState)

theorem flattened (p : Profile) (slot : Nat) :
    let w := p.link slot
    w.flatten.imports = p.openCalls ∧ w.flatten.exports = [p.leafExport slot] ∧
      w.flatten.wires = [⟨p.caller, p.site.offset, p.target⟩] :=
  Silmaril.Proofs.Elf.Corpus.SqliteLinkedFatalCall.flattened p slot

/-- Retire the recorded CALL and the accepted leaf's first return under the
shared executable mapping and stack premises. -/
theorem linkedCut {p : Profile} {bias : Nat} {pre : MState} (ready : Ready p bias pre) :
    ∃ final, Returned p bias pre [store (stackSlot pre), load (stackSlot pre)]
      (fatalEval (input pre)) final :=
  Silmaril.Proofs.Elf.Corpus.SqliteLinkedFatalCall.linkedCut ready

end Silmaril.Elf.Corpus.SqliteLinkedFatalCall
