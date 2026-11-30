module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Interpretation
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Access
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Allocation
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Deallocation

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Iris Iris.BI
open Operational (Location LockState)

variable {GF : BundledGFunctors}
local bi (IProp GF)

/-- Allocate the full concrete heap and an empty block-freeability authority,
as in frozen `adequacy.v`. No client heap fragments are issued. -/
theorem heap_init [LRustPreG GF] {heap : Heap} (finite : heap.Finite) :
    ⊢ |==> ∃ γ, heapCtxAt (GF := GF) γ heap :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_init finite

theorem heapCtx_finite [LRustG GF] (heap : Heap) : heapCtx (GF := GF) heap ⊢ ⌜heap.Finite⌝ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heapCtx_finite heap

/-- Fresh allocation updates both authorities and issues the entire block
freeability token and the full points-to assertion for each poison cell. -/
theorem heap_alloc [LRustG GF] {heap : Heap} {l : Location} {n : Nat}
    (positive : 0 < n) (fresh : ∀ i, heap (l.shift i) = none) :
    heapCtx (GF := GF) heap ==∗ heapCtx (heap.initMem l n) ∗
      freeable l 1 n ∗ mapstoVec l 1 (List.replicate n (.lit .poison)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_alloc positive fresh

/-- Whole-block ownership and full idle cells justify the exact-range guard
and remove the cells and the freeability entry together. -/
theorem heap_free [LRustG GF] {heap : Heap} {l : Location} (vs : List Value) :
    heapCtx (GF := GF) heap ∗ mapstoVec l 1 vs ∗ freeable l 1 vs.length ==∗
      ⌜0 < vs.length⌝ ∗
      ⌜∀ i, (heap (l.shift i)).isSome ↔ 0 ≤ i ∧ i < (vs.length : Int)⌝ ∗
      heapCtx (heap.freeMem l vs.length) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_free vs

/-- A read fragment agrees on the closed value and accounts for its own readers.
Other fragments can account for the remaining readers. -/
theorem heap_readers [LRustG GF] {heap : Heap} {l : Location} {q : Qp} {v : Value} (n : Nat) :
    heapCtx (GF := GF) heap ∗ mapstoState l q (.rst n) v ⊢
      ⌜∃ rest, heap l = some ⟨.rst (n + rest), v⟩⌝ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_readers n

/-- A full fragment determines the exact concrete lock state and closed value. -/
theorem heap_full_lookup [LRustG GF] {heap : Heap} {l : Location} (lock : LockState) (v : Value) :
    heapCtx (GF := GF) heap ∗ mapstoState l 1 lock v ⊢ ⌜heap l = some ⟨lock, v⟩⌝ :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_full_lookup lock v

/-- Taking or releasing a non-atomic read updates the fragment's reader count
while preserving the other readers, the payload and block freeability. -/
theorem heap_reader_update [LRustG GF] {heap : Heap} {l : Location} {q : Qp} {v : Value} (n m : Nat) :
    heapCtx (GF := GF) heap ∗ mapstoState l q (.rst n) v ==∗
      ∃ rest, ⌜heap l = some ⟨.rst (n + rest), v⟩⌝ ∗
        heapCtx (heap.set l ⟨.rst (m + rest), v⟩) ∗ mapstoState l q (.rst m) v :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_reader_update n m

/-- Full ownership supports SC writes and both phases of a non-atomic write.
For phase one the caller uses the same payload on both sides. -/
theorem heap_full_update [LRustG GF] {heap : Heap} {l : Location} (before after : LockState) (v w : Value) :
    heapCtx (GF := GF) heap ∗ mapstoState l 1 before v ==∗
      ⌜heap l = some ⟨before, v⟩⌝ ∗
        heapCtx (heap.set l ⟨after, w⟩) ∗ mapstoState l 1 after w :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.heap_full_update before after v w

end Silmaril.Semantics.Rust.RustBelt.CPS
