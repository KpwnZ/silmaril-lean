module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

/-- Install the callee that loads and returns a scalar at the frozen f call. -/
@[expose] def installReadF (program : OpenCall.Program) (p : Sparse.Place) : OpenCall.Program :=
  fun name => if name = "f" then some (Callee.Read.fn p) else program name

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
