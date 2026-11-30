module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Memcpy.Loop

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Iris Iris.BI
open Operational (Location)

variable {GF : BundledGFunctors} [LRustG GF]
local bi (IProp GF)

/-- Frozen [`wp_memcpy`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/memcpy.v#L23-39)
(SHA-256 `2ea3096ee7218bc3e59ae0dd1690d2af16ef1f2e9ce76e41973289efa6ea0439`).
The returned value is poison. The destination owns the copied vector
and the source retains its original points-to fraction for that vector. -/
theorem wp_memcpy (E : CoPset) (dst src : Location) (old vs : List Value) (q : Qp) (n : Int)
    (dstSize : (old.length : Int) = n) (srcSize : (vs.length : Int) = n) :
    mapstoVec (GF := GF) dst 1 old ∗ mapstoVec src q vs ⊢
      WP (memcpyExpr (.lit (.loc dst)) (.lit (.int n)) (.lit (.loc src))) @ E {{ w,
        ⌜w = .lit .poison⌝ ∗ mapstoVec dst 1 vs ∗ mapstoVec src q vs }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Memcpy.wp_memcpy E dst src old vs q n dstSize srcSize

end Silmaril.Semantics.Rust.RustBelt.CPS
