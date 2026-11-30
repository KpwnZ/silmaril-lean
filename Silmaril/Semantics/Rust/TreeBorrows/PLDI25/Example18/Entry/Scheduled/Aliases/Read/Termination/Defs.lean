module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read

/-- Dispatch is restricted to the two literal callees with closed arguments.
The only named lets return their binding. The remaining forms are the
local caller operations and the fixed store scripts of the physical peers. -/
@[expose] def FiniteCode : Source.Expr → Prop
  | .val _ | .place _ => True
  | .call fn arg =>
      (fn = .val [.function "f"] ∨ fn = .val [.function "g"]) ∧ arg.toResult.isSome = true
  | .letE none rhs body => FiniteCode rhs ∧ FiniteCode body
  | .letE (some name) rhs body => FiniteCode rhs ∧ body = .var name
  | .copy e | .deref e _ | .free e | .endCall e => FiniteCode e
  | .write p v => FiniteCode p ∧ FiniteCode v
  | _ => False

/-- The call budget pays for dispatch to the copy and binding. The caller's
discard is counted separately by the surrounding let. -/
@[expose] def codeRank : Source.Expr → Nat
  | .call _ _ => 3
  | .letE _ rhs body => codeRank rhs + codeRank body + 1
  | .copy e | .deref e _ | .free e | .endCall e => codeRank e + 1
  | .write p v => codeRank p + codeRank v + 1
  | _ => 0

@[expose] def threadRank : Thread → Nat
  | .inl e => codeRank e
  | .inr _ => 0

@[expose] def poolRank (pool : Pool) : Nat :=
  (pool.threads.map threadRank).sum

/-- All physically present running slots use the finite reader/caller syntax. -/
@[expose] def FinitePoolCode (pool : Pool) : Prop :=
  ∀ {i : Nat} {e : Source.Expr}, pool.threads[i]? = some (.inl e) → FiniteCode e

/-- The actual table entries used by the two permitted calls. -/
structure ReaderTables (program : OpenCall.Program) (pF pG : Sparse.Place) : Prop where
  installedF : program "f" = some (Callee.Read.fn pF)
  installedG : program "g" = some (Callee.Read.fn pG)

open Concurrent (PoolSteps)

/-- A bound on every finite schedule in the original pool runtime. -/
@[expose] def SelectionBound (program : OpenCall.Program) (initial : Pool) (budget : Nat) : Prop :=
  ∀ {schedule : List Nat} {last : Pool}, PoolSteps (Step program) initial schedule last →
    schedule.length ≤ budget

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
