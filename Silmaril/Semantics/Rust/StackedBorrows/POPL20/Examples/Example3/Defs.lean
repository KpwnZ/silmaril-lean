module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example1.Defs

/-!
# POPL 2020 Example 3

Literal bodies of frozen
[`ex3_unopt`, `ex3_opt_1`, and `ex3_opt_2`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex3.v#L10-55).
The SHA-256 of that artifact file is
`26ddef2a9d9d31f1dbceead296e462557f4afd6079cf076a75f29897c24404b7`.
The binders expand frozen
[`new_place` and `retag_place`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang.v#L388-401).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example3

abbrev intType : PointeeType := Example1.intType
abbrev refType : PointeeType := Example1.refType

def afterAllocate (place rest : Expr) : Expr :=
  .letE .anon
    (.letE (.named "p") place
      (.write (.var "p") (.retag (.copy (.var "p")) (.ref true) intType .fnEntry)))
    rest

def commonBody (input place rest : Expr) : Expr :=
  .letE (.named "x")
    (.letE (.named "x") (.alloc refType)
      (.letE .anon (.write (.var "x") input) (.var "x")))
    (afterAllocate place rest)

def store (place : Expr) (z : Int) : Expr :=
  .write (.deref (.copy place) intType) (.value [.int z])

def sourceTail (place : Expr) : Expr :=
  .letE .anon (store place 42)
    (.letE (.named "v") (.call (.value [.fnPtr "f"]) [])
      (.letE .anon (store place 13) (.letE .anon (.free place) (.var "v"))))

def targetTail (keepFirst : Bool) (place : Expr) : Expr :=
  let moved : Expr := .letE .anon (store place 13)
    (.letE (.named "v") (.call (.value [.fnPtr "f"]) [])
      (.letE .anon (.free place) (.var "v")))
  if keepFirst then .letE .anon (store place 42) moved else moved

def ex3_unopt : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (sourceTail (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, afterAllocate, sourceTail, store, Binder.bind, Expr.Valid, Expr.listValid]

def ex3_opt_1 : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (targetTail true (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, afterAllocate, targetTail, store, Binder.bind, Expr.Valid, Expr.listValid]

def ex3_opt_2 : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (targetTail false (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, afterAllocate, targetTail, store, Binder.bind, Expr.Valid, Expr.listValid]

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example3
