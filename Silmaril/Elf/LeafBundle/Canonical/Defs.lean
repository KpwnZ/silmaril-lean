module

public import Silmaril.Elf.LeafBundle.Defs
public import Silmaril.X86.PureLeaf.Canonical.Defs

/-! # Canonical pure validation against a LeafBundle receipt

The inventory reader supplies the artifact and exact symbol slice. Lean
checks the join with the logical declaration and validates the supplied bytes.
-/

@[expose] public section

namespace Silmaril.Elf.LeafBundle.Canonical

open Silmaril.X86.PureLeaf (RegisterOp)
open Silmaril.X86.PureLeaf.Canonical (Arg Expr Rejection validate)

inductive ReceiptRejection where
  | identity | fileKind | interface | abi | missing | extent | relocations
  | body (reason : Rejection)
  deriving DecidableEq, Repr

/-- Validate the whole symbol from a final linked ELF receipt. The optional
register body can come from a straight-line LeafBundle or DASL target. -/
def validateReceipt (artifact : Artifact) (row : RowDecl) (receipt : RowReceipt)
    (args : List Arg) (calls : List String := []) (body : Option (List RegisterOp) := none) :
    Except ReceiptRejection Expr :=
  if artifact.kind = .relocatable then .error .fileKind
  else if row.declaration.abi ≠ .sysv64 then .error .abi
  else if row.declaration.signature ≠ .registers ∨ row.declaration.contract ≠ .returnSlot then
    .error .interface
  else if artifact.id.isEmpty ∨ artifact.sha256.length ≠ 64 ∨ receipt.id.isEmpty ∨
      receipt.sourceSymbol.isEmpty ∨ receipt.id ≠ row.declaration.symbol ∨
      receipt.sourceSymbol ≠ row.sourceSymbol then
    .error .identity
  else match receipt.slice with
    | none => .error .missing
    | some slice =>
      if !slice.check artifact then .error .extent
      else if slice.hasRelocation then .error .relocations
      else (validate slice.functionObject args calls body).mapError .body

end Silmaril.Elf.LeafBundle.Canonical
