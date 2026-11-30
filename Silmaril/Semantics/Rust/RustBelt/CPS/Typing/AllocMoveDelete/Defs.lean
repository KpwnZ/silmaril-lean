module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Memcpy.Defs

/-!
The destination uses the multi-cell `letalloc` expansion from frozen
[`new_delete.v:47–49`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/new_delete.v#L47-49).
Initialization uses positive allocation, non-atomic writes and an offset from
[`lang.v:257–258,290–300,335–345`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lang.v#L257-345).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

namespace AllocMoveDelete

def unitAddress : Value := .lit (.loc ⟨0, 0⟩)

def deleteChildren (left right ret : Expr) : Expr :=
  .letIn .anon (deleteExpr 1 left)
    (.letIn .anon (deleteExpr 1 right) (.app ret [unitAddress.toExpr]))

def deleteDestination (dst left right ret : Expr) : Expr :=
  .letIn .anon (.free (.lit (.int 2)) dst) (deleteChildren left right ret)

def moveAndDelete (dst src left right ret : Expr) : Expr :=
  .letIn .anon (memcpyExpr dst (.lit (.int 2)) src)
    (.letIn .anon (deleteExpr 2 src) (deleteDestination dst left right ret))

def allocateDestination (src left right ret : Expr) : Expr :=
  .letIn (.named "destination") (newExpr 2)
    (moveAndDelete (.var "destination") src left right ret)

def initializeSource (src left right ret : Expr) : Expr :=
  .letIn .anon (.write .na1 left (.lit (.int 17)))
    (.letIn .anon (.write .na1 right (.lit (.int (-9))))
      (.letIn .anon (.write .na1 src left)
        (.letIn .anon (.write .na1 (.binOp .offset src (.lit (.int 1))) right)
          (allocateDestination src left right ret))))

def allocateSource (left right ret : Expr) : Expr :=
  .letIn (.named "source") (.alloc (.lit (.int 2)))
    (initializeSource (.var "source") left right ret)

def allocateRight (left ret : Expr) : Expr :=
  .letIn (.named "right") (.alloc (.lit (.int 1))) (allocateSource left (.var "right") ret)

def allocMoveDeleteBody (ret : Expr) : Expr :=
  .letIn (.named "left") (.alloc (.lit (.int 1))) (allocateRight (.var "left") ret)

end AllocMoveDelete

/-- A closed nullary main. Allocate and initialize two boxed integers and their
source block, move both boxes into a new destination, delete all four blocks,
then jump to the supplied continuation with a boxed unit. -/
def allocMoveDeleteMain : Value :=
  .recursive .anon [.named "return"] (AllocMoveDelete.allocMoveDeleteBody (.var "return")) rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
