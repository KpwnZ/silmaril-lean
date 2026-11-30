module

public import Silmaril.X86.FramedLeaf.Spill.Defs
import Silmaril.Proofs.X86.FramedLeaf.Spill.Get4
import Silmaril.Proofs.X86.FramedLeaf.Spill.Put4

public section

namespace Silmaril.X86.FramedLeaf.Spill

/-- `sqlite3Get4byte` at `-O0` returns the big-endian value of the four bytes at
RDI, restores RBP and writes only its frame. -/
theorem get4_correct (entry : Word) : Correct .get4 entry :=
  Proofs.X86.FramedLeaf.Spill.get4_correct entry

/-- `sqlite3Put4byte` at `-O0` writes ESI big-endian to the four bytes at RDI,
restores RBP and writes only its frame and the destination. -/
theorem put4_correct (entry : Word) : Correct .put4 entry :=
  Proofs.X86.FramedLeaf.Spill.put4_correct entry

/-- A rule accepts exactly its pinned encoding. -/
theorem check_iff {rule : Rule} {code : List Byte} : check rule code = true ↔ code = rule.bytes := by
  simp [check]

end Silmaril.X86.FramedLeaf.Spill
