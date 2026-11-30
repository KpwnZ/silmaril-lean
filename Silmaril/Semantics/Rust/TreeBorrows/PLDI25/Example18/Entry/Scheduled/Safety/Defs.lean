module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

/-- A grammar closed under source reductions after entry. Function calls
are the two literal Example 18 calls with their original closed arguments.
Admitted substituted bodies use a subset of this grammar. -/
@[expose] def SourceContinuation (m : PhaseScheduler.Model) : Source.Expr → Prop
  | .val _ | .place _ => True
  | .call fn arg =>
      (fn = .val [.function "f"] ∧ arg = m.argFS.toExpr) ∨
      (fn = .val [.function "g"] ∧ arg = m.argGS.toExpr)
  | .letE binder rhs body =>
      binder = none ∧ SourceContinuation m rhs ∧ SourceContinuation m body
  | .copy e | .deref e _ | .free e | .endCall e => SourceContinuation m e
  | .write p v => SourceContinuation m p ∧ SourceContinuation m v
  | _ => False

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
