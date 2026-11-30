module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3.Defs

/-!
# POPL 2020 Example 1, load sinking

Literal bodies of frozen
[`ex1_down_unopt` and `ex1_down_opt`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex1_down.v#L10-41).
The SHA-256 of that artifact file is
`6dd6d82a9030ccc6ca66efde5fdc323a09482e75e8b5dd2dabe6de66ad61646d`.
The mutable FnEntry prefix uses the same expansions of
[`new_place` and `retag_place`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang.v#L388-401)
as frozen `ex3.v`.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example1Down

open Example3 (commonBody intType)

def sourceTail (place : Expr) : Expr :=
  .letE (.named "v") (.copy (.deref (.copy place) intType))
    (.letE .anon (.call (.value [.fnPtr "f"]) [])
      (.letE .anon (.free place) (.var "v")))

def targetTail (place : Expr) : Expr :=
  .letE .anon (.call (.value [.fnPtr "f"]) [])
    (.letE (.named "v") (.copy (.deref (.copy place) intType))
      (.letE .anon (.free place) (.var "v")))

def ex1_down_unopt : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (sourceTail (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, Example3.afterAllocate, sourceTail,
      Binder.bind, Expr.Valid, Expr.listValid]

def ex1_down_opt : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (targetTail (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, Example3.afterAllocate, targetTail,
      Binder.bind, Expr.Valid, Expr.listValid]

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example1Down
