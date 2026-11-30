module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Lifting

/-!
The allocation and free rules of frozen
[`lifting.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lifting.v#L146-169)
(SHA-256 `4f3c3504f4eb8a22408bbcbe123296780dd62f070bb2984c1f61448d03ec46e0`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Iris Iris.BI
open Operational (Location)

variable {GF : BundledGFunctors} [LRustG GF]
local bi (IProp GF)

/-- A positive allocation returns a location with the whole block's freeability
token and full ownership of its poison-initialized cells. -/
theorem wp_alloc (E : CoPset) {size : Int} (positive : 0 < size) :
    ⊢ WP (Expr.alloc (.lit (.int size))) @ E {{ w,
      ∃ l : Location, ⌜w = .lit (.loc l)⌝ ∗
        freeable l 1 size.toNat ∗ mapstoVec l 1 (List.replicate size.toNat (.lit .poison)) }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.wp_alloc E positive

/-- Free consumes all the idle points-to assertions and the full freeability token. -/
theorem wp_free (E : CoPset) (l : Location) (vs : List Value) :
    mapstoVec (GF := GF) l 1 vs ∗ freeable l 1 vs.length ⊢
      WP (Expr.free (.lit (.int vs.length)) (.lit (.loc l))) @ E {{ w, ⌜w = .lit .poison⌝ }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.wp_free E l vs

end Silmaril.Semantics.Rust.RustBelt.CPS
