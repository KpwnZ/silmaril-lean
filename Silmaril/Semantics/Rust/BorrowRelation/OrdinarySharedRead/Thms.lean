module

public import Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Defs
import Silmaril.Proofs.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Trace

public section

namespace Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead

open StackedBorrows

/-- The word embedding preserves the unsigned value of every input byte. -/
theorem wordOfByte_toNat (byte : UInt8) : (wordOfByte byte).toNat = byte.toNat :=
  Proofs.Semantics.Rust.BorrowRelation.OrdinarySharedRead.wordOfByte_toNat byte

/-- A matching top shared item grants a read at index zero with the same stack,
for any active call list. -/
theorem stack_access {stack : POPL20.Stack} {tag : Nat} (top : TopShared stack tag)
    (calls : POPL20.ActiveCalls) : POPL20.AccessRel stack .read (.tagged tag) calls 0 stack :=
  Proofs.Semantics.Rust.BorrowRelation.OrdinarySharedRead.stack_access top calls

/-- The canonical shared retag is reachable from the initial state of every byte. -/
theorem tree_shared_exists (byte : UInt8) : ∃ tree,
    (TreeBorrows.State.initial byte).step (.retag .root .shared) =
      .ok (tree, .retagged treeTag) :=
  Proofs.Semantics.Rust.BorrowRelation.OrdinarySharedRead.tree_shared_exists byte

/-- Every finite ordinary read history through the selected slot succeeds in all
three models and returns the same bytes, embedded as words for RustBelt. -/
theorem agreement {belt : RustBelt.State} {location : RustBelt.Location}
    {stack : POPL20.Stack} {tag : Nat} {byte : UInt8} {tree : TreeBorrows.State}
    (related : Related belt location stack tag byte tree) (calls : POPL20.ActiveCalls)
    (handles : List RustBelt.Handle) (admitted : HandlesAt belt location handles) :
    let bytes := List.replicate handles.length byte
    RustBelt.run belt (handles.map (fun handle => ⟨handle, .read⟩)) =
        .ok (belt, bytes.map (fun b => .value (wordOfByte b))) ∧
      stackReads byte calls tag stack handles.length = some (stack, bytes) ∧
      tree.run (handles.map (fun _ => .read treeTag)) =
        .ok (tree, bytes.map TreeBorrows.Observation.read) :=
  Proofs.Semantics.Rust.BorrowRelation.OrdinarySharedRead.agreement related calls handles admitted

end Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead
