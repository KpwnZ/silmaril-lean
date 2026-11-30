module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Defs
public import Iris.Instances.Lib.Token

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std
open Operational (Location)

variable {GF : BundledGFunctors}
local bi (IProp GF)

def spawnN : Namespace := lrustN .@ "spawn"

/-- Frozen `finish` (`lang/lib/spawn.v:15–19`). The result cell is
written non-atomically before the SC store to the completion flag. -/
def finishBody : Expr :=
  .letIn .anon (.write .na1 (.binOp .offset (.var "c") (.lit (.int 1))) (.var "v"))
    (.letIn .anon (.write .sc (.var "c") (.lit (.int 1))) (.lit .poison))

def finishFn : Value := .recursive .anon [.named "c", .named "v"] finishBody rfl

def completionValue (done : Bool) : Value := .lit (.int (if done then 1 else 0))

variable [LRustG GF] [TokenG GF]

/-- Frozen `spawn_inv` (`lang/lib/spawn.v:41–44`). Once joined, the
invariant retains both exclusive tokens and no longer owns the cells. -/
def spawnInvariant (γf γj : GName) (c : Location) (result : Value → IProp GF) : IProp GF :=
  iprop((token γf ∗ token γj) ∨
    ∃ done : Bool, mapsto c 1 (completionValue done) ∗
      (if done then ∃ v, mapsto (c.shift 1) 1 v ∗ result v ∗ token γf else True))

/-- The finish side owns the exclusive writer token and the result cell. -/
def finishHandle (c : Location) (result : Value → IProp GF) : IProp GF :=
  iprop(∃ (γf γj : GName) (old : Value), token γf ∗ mapsto (c.shift 1) 1 old ∗
    inv spawnN (spawnInvariant γf γj c result))

/-- The join side retains the other exclusive token and full two-cell
freeability, with the frozen boxed result conversion. -/
def joinHandle (c : Location) (result : Value → IProp GF) : IProp GF :=
  iprop(∃ (γf γj : GName) (stored : Value → IProp GF),
    token γj ∗ freeable c 1 2 ∗ inv spawnN (spawnInvariant γf γj c stored) ∗
      □ ∀ v, stored v -∗ result v)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
