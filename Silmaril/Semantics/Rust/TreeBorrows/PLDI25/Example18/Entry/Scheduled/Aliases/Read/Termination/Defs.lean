module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read

/-- The two outer call sites use closed arguments. The nested adapter also
admits a single separately certified table name. -/
@[expose] def FiniteCodeAt (nested : Bool) : Source.Expr → Prop
  | .val _ | .place _ => True
  | .call fn arg =>
      (match nested with
      | false => fn = .val [.function "f"] ∨ fn = .val [.function "g"]
      | true => (fn = .val [.function "f"] ∨ fn = .val [.function "g"]) ∨ fn = .val [.function "h"]) ∧
        arg.toResult.isSome = true
  | .letE none rhs body => FiniteCodeAt nested rhs ∧ FiniteCodeAt nested body
  | .letE (some name) rhs body => FiniteCodeAt nested rhs ∧ body = .var name
  | .copy e | .deref e _ | .free e | .endCall e => FiniteCodeAt nested e
  | .write p v => FiniteCodeAt nested p ∧ FiniteCodeAt nested v
  | _ => False

abbrev FiniteCode := FiniteCodeAt false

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
@[expose] def FinitePoolCodeAt (nested : Bool) (pool : Pool) : Prop :=
  ∀ {i : Nat} {e : Source.Expr}, pool.threads[i]? = some (.inl e) → FiniteCodeAt nested e

abbrev FinitePoolCode := FinitePoolCodeAt false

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
