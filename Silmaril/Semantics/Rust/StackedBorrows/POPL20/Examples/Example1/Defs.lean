module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Defs

/-!
# POPL 2020 Example 1

Literal bodies of frozen [`ex1_unopt` and `ex1_opt`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex1.v#L1-48).
The SHA-256 of that artifact file is
`b4c8a8b3be3fcfd8d4e64f82897826ea83d9f81f5c45c2ee9ce14e90e2f86bf3`.
The allocation and retag binders expand frozen [`new_place` and `retag_place`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang.v#L388-401).
The paper's integer occupies one scalar in this model.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example1

abbrev intType : PointeeType := .fixedSize 1

abbrev refType : PointeeType := .reference (.ref true) intType

def afterAllocate (place rest : Expr) : Expr :=
  .letE .anon
    (.letE (.named "p") place
      (.write (.var "p") (.retag (.copy (.var "p")) (.ref true) intType .default)))
    (.letE .anon (.call (.value [.fnPtr "f"]) [])
      (.letE .anon (.write (.deref (.copy place) intType) (.value [.int 42])) rest))

def commonBody (input place : Expr) (rest : Expr) : Expr :=
  .letE (.named "x")
    (.letE (.named "x") (.alloc refType)
      (.letE .anon (.write (.var "x") input) (.var "x")))
    (afterAllocate place rest)

def sourceTail (place : Expr) : Expr :=
  .letE .anon (.call (.value [.fnPtr "g"]) [])
    (.letE (.named "v") (.copy (.deref (.copy place) intType))
      (.letE .anon (.free place) (.var "v")))

def targetTail (place : Expr) : Expr :=
  .letE (.named "v") (.copy (.deref (.copy place) intType))
    (.letE .anon (.call (.value [.fnPtr "g"]) [])
      (.letE .anon (.free place) (.var "v")))

def ex1_unopt : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (sourceTail (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, afterAllocate, sourceTail, Binder.bind, Expr.Valid, Expr.listValid]

def ex1_opt : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (targetTail (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, afterAllocate, targetTail, Binder.bind, Expr.Valid, Expr.listValid]

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example1
