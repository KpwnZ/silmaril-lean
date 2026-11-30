module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read

/-- The callee binds the loaded value and returns that binding. -/
@[expose] def body (p : Sparse.Place) : Source.Expr :=
  .letE (some "loaded") (.copy (.place p)) (.var "loaded")

@[expose] def loaded (value : Sparse.Scalar) : Source.Expr :=
  .letE (some "loaded") (.val [value]) (.var "loaded")

@[expose] def fn (p : Sparse.Place) : OpenCall.Function :=
  ⟨"argument", body p⟩

/-- Pending reductions before the enclosing caller let consumes the result. -/
@[expose] def rank : Source.Expr → Nat
  | .letE _ (.copy _) _ => 2
  | .letE _ (.val _) _ => 1
  | _ => 0

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read
