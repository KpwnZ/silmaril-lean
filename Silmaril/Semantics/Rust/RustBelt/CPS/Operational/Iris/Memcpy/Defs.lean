module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

/-- The frozen recursive [`memcpy`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lib/memcpy.v#L6-16).
The false branch reads and writes one cell, then advances both pointers and
decrements the signed length. The true branch returns poison. -/
def memcpyFn : Value :=
  .recursive (.named "memcpy") [.named "dst", .named "len", .named "src"]
    (.case (.binOp .le (.var "len") (.lit (.int 0)))
      [.letIn .anon (.write .na1 (.var "dst") (.read .na1 (.var "src")))
        (.app (.var "memcpy")
          [.binOp .offset (.var "dst") (.lit (.int 1)),
           .binOp .minus (.var "len") (.lit (.int 1)),
           .binOp .offset (.var "src") (.lit (.int 1))]),
       .lit .poison]) rfl

/-- Application of the frozen closure to its three operands. -/
def memcpyExpr (dst len src : Expr) : Expr := .app memcpyFn.toExpr [dst, len, src]

end Silmaril.Semantics.Rust.RustBelt.CPS
