module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Fork

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Iris Iris.BI

variable {GF : BundledGFunctors} [LRustG GF]
local bi (IProp GF)

/-- Frozen `wp_fork` (`lifting.v:79–85`) with a post-step update.
The sole spawned expression runs at the full mask. The parent returns poison. -/
theorem wp_fork_fupd (E : CoPset) (child : Expr) (post : Value → IProp GF) :
    (▷ |={E}=> (WP child {{ _v, True }} ∗ post (.lit .poison))) ⊢
      WP (Expr.fork child) @ E {{ post }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.wp_fork_fupd E child post

end Silmaril.Semantics.Rust.RustBelt.CPS
