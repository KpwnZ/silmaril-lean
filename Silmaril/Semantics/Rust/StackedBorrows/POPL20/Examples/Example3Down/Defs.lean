module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example3.Defs

/-!
# POPL 2020 Example 3, store sinking

Literal bodies of frozen
[`ex3_down_unopt`, `ex3_down_opt_1`, and `ex3_down_opt_2`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex3_down.v#L10-55).
The SHA-256 of that artifact file is
`36621e10ef2bc7004faa94fb7b5db2f293ee5ded381fde1cd2aff2ab9c9ab62e`.
The unoptimized body and the expansions of `new_place` and `retag_place`
are the same as in frozen `ex3.v`.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example3Down

open Example3 (commonBody store)

def afterCall (keepFirst : Bool) (place : Expr) : Expr :=
  let last : Expr := .letE .anon (store place 13) (.letE .anon (.free place) (.var "v"))
  if keepFirst then .letE .anon (store place 42) last else last

def targetTail (keepFirst : Bool) (place : Expr) : Expr :=
  .letE (.named "v") (.call (.value [.fnPtr "f"]) []) (afterCall keepFirst place)

def ex3_down_unopt : FunctionDef := Example3.ex3_unopt

def ex3_down_opt_1 : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (targetTail true (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, Example3.afterAllocate, targetTail, afterCall, store,
      Binder.bind, Expr.Valid, Expr.listValid]

def ex3_down_opt_2 : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (targetTail false (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, Example3.afterAllocate, targetTail, afterCall, store,
      Binder.bind, Expr.Valid, Expr.listValid]

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example3Down
