module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite

open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes)

/-- A finite physical schedule over the actual append-capable primitive. -/
inductive Steps (program : OpenCall.Program) : Pool → List Nat → Pool → Prop where
  | refl {p} : Steps program p [] p
  | cons {p next last i spawned schedule} :
      Step program p i spawned next → Steps program next schedule last → Steps program p (i :: schedule) last

/-- Every live index in every actually reachable physical pool can take
a step, including a step that appends a child. -/
@[expose] def Safe (program : OpenCall.Program) (initial : Pool) : Prop :=
  ∀ {schedule last}, Steps program initial schedule last →
    ∀ {i e}, last.threads[i]? = some (.inl e) → ∃ spawned next, Step program last i spawned next

/-- At most one peer has a pending fork. Its two scripts and disjoint
split are certified in advance. The footprint index is for the current
physical pool, including any child that has already been born. -/
inductive Related (m : Model) : List Footprint → Pool → Pool → Prop where
  | settled {fs t s} : Aliases.Related m fs t s → Related m fs t s
  | pending {fs j parent child parentT parentS childT childS t s} :
      Split fs j parent child → Pending m fs j parent child parentT parentS childT childS t s →
      Related m fs t s

structure Adequacy (m : Model) (target source : Pool) : Prop where
  targetSafe : Safe m.targetProgram target
  returns : ∀ {schedule last i v}, Steps m.targetProgram target schedule last →
    last.threads[i]? = some (.inr v) →
    ∃ matched sourceLast w, MatchesSchedule schedule matched ∧
      Steps m.sourceProgram source matched sourceLast ∧
      sourceLast.threads[i]? = some (.inr w) ∧ Observes m i last v sourceLast w

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite
