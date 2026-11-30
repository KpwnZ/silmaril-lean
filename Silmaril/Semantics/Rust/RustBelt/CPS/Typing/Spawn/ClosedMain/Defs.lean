module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.IntegerWorker.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.Algebra Iris.Std Auth Lifetime

/-- The base typing functors and frozen `spawnΣ` at a fresh index. -/
noncomputable def spawnTypeSigma : BundledGFunctors :=
  typeSigma.set 14 ⟨TokenF⟩

instance : TypePreG spawnTypeSigma where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    exists 3
  cells := by exists 4
  blocks := by exists 5
  toBoxG := { elemG := by exists 6 }
  atomic := by exists 7
  intersections := by exists 8
  borrows := by exists 9
  counts := by exists 10
  inheritance := by exists 11
  toNaInvG := ⟨by exists 12⟩
  fractions := by exists 13

instance : TokenG spawnTypeSigma where
  elemG := by exists 14

namespace ClosedSpawnJoin

def returnUnit (ret : Expr) : Expr :=
  .letIn (.named "unit") (newExpr 0) (.app ret [.var "unit"])

def deleteResult (r ret : Expr) : Expr :=
  .letIn .anon (deleteExpr 1 r) (returnUnit ret)

def joinCall (handle ret : Expr) : Expr :=
  letCall joinBoxFn.toExpr [handle] (.named "result") (deleteResult (.var "result") ret)

def spawnCall (arg ret : Expr) : Expr :=
  letCall (spawnLibraryFn intCallOnce).toExpr [arg] (.named "handle") (joinCall (.var "handle") ret)

def initializeEnv (arg ret : Expr) : Expr :=
  .letIn .anon (.write .na1 arg (.lit (.int 37))) (spawnCall arg ret)

def spawnJoinMainBody (ret : Expr) : Expr :=
  .letIn (.named "env") (newExpr 1) (initializeEnv (.var "env") ret)

end ClosedSpawnJoin

/-- Allocate the worker's environment, call the typed spawn and join
values, delete the result box, and return a zero-size box of unit. -/
def closedSpawnJoinMain : Value :=
  .recursive .anon [.named "return"] (ClosedSpawnJoin.spawnJoinMainBody (.var "return")) rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
