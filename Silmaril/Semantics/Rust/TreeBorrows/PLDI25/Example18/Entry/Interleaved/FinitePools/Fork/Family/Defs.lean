module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family

open PhaseScheduler (Model)
open OpenCall (seq)

structure Plan where
  parent : Footprint
  child : Footprint
  parentT : Source.Expr
  parentS : Source.Expr
  childT : Source.Expr
  childS : Source.Expr

/-- Like footprints, list cell `j` belongs to physical peer slot `j + 1`.
A new child gets an ordinary slot with no fork certificate. -/
abbrev Plans := List (Option Plan)

@[expose] def pendingAt (plans : Plans) (i : Nat) : Option Plan :=
  match i with
  | 0 => none
  | j + 1 => plans[j]?.join

@[expose] def consume (plans : Plans) (j : Nat) : Plans :=
  plans.set j none ++ [none]

@[expose] def remaining (plans : Plans) : Nat :=
  plans.countP Option.isSome

/-- In the ordinary matcher only, replace pending threads with returned
threads at their original indices. The shared state is the actual state. -/
@[expose] def mask (plans : Plans) (p : Pool) : Pool :=
  ⟨p.threads.mapIdx (fun i thread =>
    if (pendingAt plans i).isSome then .inr (.val []) else thread), p.state⟩

structure Certified (m : Model) (fs : List Footprint) (j : Nat) (plan : Plan) (t s : Pool) : Prop where
  split : Split fs j plan.parent plan.child
  target : t.threads[j + 1]? = some (.inl (seq (.fork plan.childT) plan.parentT))
  source : s.threads[j + 1]? = some (.inl (seq (.fork plan.childS) plan.parentS))
  parentScript : Script m.scalarRel plan.parent plan.parentT plan.parentS
  childScript : Script m.scalarRel plan.child plan.childT plan.childS

/-- The ordinary relation supplies each union footprint's permits and the
aliased caller frame. Each occupied certificate is checked at its unique
physical slot on the original pools. -/
structure Related (m : Model) (fs : List Footprint) (plans : Plans) (t s : Pool) : Prop where
  length : plans.length = fs.length
  framed : Aliases.Related m fs (mask plans t) (mask plans s)
  atPending : ∀ {j plan}, plans[j]? = some (some plan) → Certified m fs j plan t s

/-- Physical facts common to the two executions of a selected fork. -/
structure Birth (program : OpenCall.Program) (i : Nat) (plan : Plan) (t s t' s' : Pool) : Prop where
  sourceStep : Step program s i [plan.childS] s'
  states : t'.state = t.state ∧ s'.state = s.state
  lengths : t'.threads.length = t.threads.length + 1 ∧ s'.threads.length = s.threads.length + 1
  childSlots : t'.threads[t.threads.length]? = some (asThread plan.childT) ∧
    s'.threads[t.threads.length]? = some (asThread plan.childS)
  oldLookups : ∀ k, k < t.threads.length → k ≠ i →
    t'.threads[k]? = t.threads[k]? ∧ s'.threads[k]? = s.threads[k]?

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
