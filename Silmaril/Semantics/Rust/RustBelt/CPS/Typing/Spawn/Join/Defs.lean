module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Protocol.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Operational (Location)

/-- The successful arm of frozen `join` reads the result before freeing
the two-cell block and returns the loaded value. -/
def joinSuccess (address : Expr) : Expr :=
  .letIn (.named "v") (.read .na1 (.binOp .offset address (.lit (.int 1))))
    (.letIn .anon (.free (.lit (.int 2)) address) (.var "v"))

/-- Frozen `join` (`lang/lib/spawn.v:20–28`). The integer Boolean cases are
ordered with the retry at zero and the successful arm at one. -/
def joinBody : Expr :=
  .case (.read .sc (.var "c")) [.app (.var "join") [.var "c"], joinSuccess (.var "c")]

def joinFn : Value := .recursive (.named "join") [.named "c"] joinBody rfl

def joinExpr (c : Location) : Expr := .app joinFn.toExpr [.lit (.loc c)]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
