module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Examples.Example2.Defs

/-!
# POPL 2020 Example 2, load sinking

Literal bodies of frozen [`ex2_down_unopt` and `ex2_down_opt`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex2_down.v#L1-42).
The SHA-256 of that artifact file is
`adaa89006ea6a42b137c2160e2e861b7bc867e0e0cf8cf7e02d0851479412836`.
The allocation and retag binders expand frozen
[`new_place` and `retag_place`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang.v#L388-401).
The integer occupies one scalar in this model.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example2Down

abbrev intType : PointeeType := Example2.intType

abbrev refType : PointeeType := Example2.refType

def afterAllocate (place rest : Expr) : Expr :=
  .letE .anon
    (.letE (.named "p") place
      (.write (.var "p") (.retag (.copy (.var "p")) (.ref false) intType .fnEntry)))
    rest

def commonBody (input place rest : Expr) : Expr :=
  .letE (.named "x")
    (.letE (.named "x") (.alloc refType)
      (.letE .anon (.write (.var "x") input) (.var "x")))
    (afterAllocate place rest)

abbrev sourceTail (place : Expr) : Expr := Example2.targetTail place

abbrev targetTail (place : Expr) : Expr := Example2.sourceTail place

def ex2_down_unopt : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (sourceTail (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, afterAllocate, sourceTail, Example2.targetTail, Binder.bind, Expr.Valid, Expr.listValid]

def ex2_down_opt : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (targetTail (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, afterAllocate, targetTail, Example2.sourceTail, Binder.bind, Expr.Valid, Expr.listValid]

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example2Down
