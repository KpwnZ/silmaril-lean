module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaseClient

def shortLayout : Layout := .sum [.unit]

def wideLayout : Layout := .sum [shortLayout]

def variants : List Layout := [shortLayout, wideLayout]

def returnUnit : Expr :=
  .letIn (.named "result") (newExpr 0) (.app (.var "return") [.var "result"])

def cleanup (p : Expr) : Expr :=
  .letIn .anon (deleteExpr 3 p) returnUnit

/-- Read the tag of the short variant's owned payload at offset one before freeing the allocation. -/
def splitBranch (p : Expr) : Expr :=
  .case (.read .na1 (sumPayloadPath p)) [cleanup p]

def inspect (p : Expr) : Expr :=
  .case (.read .na1 p) [splitBranch p, cleanup p]

/-- Initialize the selected variant, then dispose of the moved-from source before the case. -/
def inject (tag width : Int) (src : Expr) : Expr :=
  .letIn (.named "examined") (newExpr 3) <|
  .letIn .anon (sumMemcpyExpr tag width (.var "examined") src) <|
  .letIn .anon (deleteExpr width src) (inspect (.var "examined"))

/-- Two closed programs choose different outer tags, with the same branch table. -/
def caseBody (wide : Bool) : Expr :=
  .letIn (.named "payload") (newExpr 1) <|
  .letIn .anon (sumUnitExpr 0 (.var "payload")) <|
  if wide then
    .letIn (.named "wide") (newExpr 2) <|
    .letIn .anon (sumMemcpyExpr 0 1 (.var "wide") (.var "payload")) <|
    .letIn .anon (deleteExpr 1 (.var "payload")) (inject 1 2 (.var "wide"))
  else inject 0 1 (.var "payload")

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaseClient
