module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read

open PhaseScheduler (Model Slot runtimePool Observe)
open OpenCall (seq callExpr)
open Concurrent (PoolSafe PoolSteps)

/-- The literal g dispatch is available when its argument is authorized.
With no authorized dispatch, only the local continuation can run. -/
@[expose] def Continuation (argG : Option Source.Result) : Source.Expr → Prop
  | .val _ | .place _ => True
  | .call fn arg => fn = .val [.function "g"] ∧ argG.map Result.toExpr = some arg
  | .letE binder rhs body => binder = none ∧ Continuation argG rhs ∧ Continuation argG body
  | .copy e | .deref e _ | .free e | .endCall e => Continuation argG e
  | .write p v => Continuation argG p ∧ Continuation argG v
  | _ => False

/-- Post-f syntax with the literal g argument. -/
abbrev Tail (argG : Source.Result) := Continuation (some argG)

/-- Exact reader redexes and their remaining reductions. A positive
index includes the caller's discard of the returned scalar. -/
@[expose] def namedReaderExpr (name : String) (p : Sparse.Place) (arg : Source.Result) (rest : Source.Expr)
    (value : Sparse.Scalar) : Nat → Source.Expr
  | 4 => seq (callExpr name arg) rest
  | 3 => seq (Callee.Read.body p) rest
  | 2 => seq (Callee.Read.loaded value) rest
  | 1 => seq (.val [value]) rest
  | _ => rest

/-- The named reader at the literal f call. -/
abbrev readerExpr := namedReaderExpr "f"

/-- Replace only the g callee. The f adapter can be composed with this table. -/
@[expose] def installReadG (program : OpenCall.Program) (p : Sparse.Place) : OpenCall.Program :=
  fun name => if name = "g" then some (Callee.Read.fn p) else program name

/-- Install the two reader bodies at the literal call sites. -/
@[expose] def installReaders (program : OpenCall.Program) (pF pG : Sparse.Place) : OpenCall.Program :=
  installReadF (installReadG program pG) pF

/-- A certified caller-visible read in an allocation other than the referent. -/
structure PublicRead (view : HeapletView) (owners : CallMap) (loc : Location)
    (t s : Sparse.State) (p : Sparse.Place) : Prop where
  store : Callee.PublicStore view owners loc t s p
  separate : p.location.1 ≠ loc.1

/-- The base tables model the admitted calls after f. The actual tables
install the named reader and retain the checked g bodies. -/
structure Handoff (m : Model) (p : Sparse.Place) (t s : Sparse.State) : Prop where
  held : PhaseScheduler.Aliases.Reserved m t s
  load : Callee.PublicStore m.view m.owners m.loc t s p

/-- Observations at the literal entry with the reader installed on both sides. -/
structure Observations (m : Model) (p : Sparse.Place) (target source : Slot) : Prop where
  targetSafe : PoolSafe (Step (installReadF m.targetProgram p)) (runtimePool target)
  returns : ∀ {schedule : List Nat} {last : Pool} {value : Source.Result},
    PoolSteps (Step (installReadF m.targetProgram p)) (runtimePool target) schedule last →
    last.threads[0]? = some (.inr value) →
    ∃ schedule' sourceLast,
      PoolSteps (Step (installReadF m.sourceProgram p)) (runtimePool source) schedule' sourceLast ∧
      sourceLast.threads[0]? = some (.inr (.val [])) ∧
      Observe m (value, last.state) (.val [], sourceLast.state)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
