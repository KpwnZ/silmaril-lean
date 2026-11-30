module

public import Silmaril.Elf.LeafBundle.Canonical.Defs
public import Silmaril.X86.PureLeaf.Canonical.Thms
import Silmaril.Proofs.Elf.LeafBundle.Canonical.Sound

public section

namespace Silmaril.Elf.LeafBundle.Canonical

open Silmaril.X86.PureLeaf (RegisterOp)
open Silmaril.X86.PureLeaf.Canonical

/-- Sound for the receipt's supplied slice under the ordinary runtime
placement and ABI premises. The host binds the receipt to an ELF file. -/
theorem validateReceipt_sound {artifact : Artifact} {row : RowDecl} {receipt : RowReceipt}
    {args : List Arg} {calls : List String} {body : Option (List RegisterOp)} {ir : Expr}
    {slice : Slice} (bound : receipt.slice = some slice)
    (h : validateReceipt artifact row receipt args calls body = .ok ir) :
    Correct slice.functionObject ir :=
  Proofs.Elf.LeafBundle.Canonical.validateReceipt_sound bound h

end Silmaril.Elf.LeafBundle.Canonical
