module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Defs

/-!
# POPL 2020 Example 2

Literal bodies of frozen [`ex2_unopt` and `ex2_opt`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/opt/ex2.v#L1-41).
The SHA-256 of that artifact file is
`72a6c771fcaa4dc8ad4668dc32faed974b616a01a79f3f88512944464e1acc44`.
The allocation and retag binders expand frozen
[`new_place` and `retag_place`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/lang.v#L388-401).
The integer occupies one scalar in this model.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example2

abbrev intType : PointeeType := .fixedSize 1

abbrev refType : PointeeType := .reference (.ref false) intType

def afterAllocate (place rest : Expr) : Expr :=
  .letE .anon
    (.letE (.named "p") place
      (.write (.var "p") (.retag (.copy (.var "p")) (.ref false) intType .default)))
    rest

def commonBody (input place rest : Expr) : Expr :=
  .letE (.named "x")
    (.letE (.named "x") (.alloc refType)
      (.letE .anon (.write (.var "x") input) (.var "x")))
    (afterAllocate place rest)

def sourceTail (place : Expr) : Expr :=
  .letE .anon (.call (.value [.fnPtr "f"]) [.copy place])
    (.letE (.named "v") (.copy (.deref (.copy place) intType))
      (.letE .anon (.free place) (.var "v")))

def targetTail (place : Expr) : Expr :=
  .letE (.named "v") (.copy (.deref (.copy place) intType))
    (.letE .anon (.call (.value [.fnPtr "f"]) [.copy place])
      (.letE .anon (.free place) (.var "v")))

def ex2_unopt : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (sourceTail (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, afterAllocate, sourceTail, Binder.bind, Expr.Valid, Expr.listValid]

def ex2_opt : FunctionDef where
  binders := [.named "i"]
  body := commonBody (.var "i") (.var "x") (targetTail (.var "x"))
  closed := by
    simp [Expr.Closed, commonBody, afterAllocate, targetTail, Binder.bind, Expr.Valid, Expr.listValid]

end Silmaril.Semantics.Rust.StackedBorrows.POPL20.Example2
