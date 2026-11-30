module

public import Silmaril.Semantics.Brookes.Divergence.Defs

/-! # Divergence-preserving weak simulation of shared-store machines -/

@[expose] public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v x y z

variable {Store : Type u} {A : Type v} {X : Type x} {Y : Type y}

/-- A logged microstep records its label and its destination control and store. -/
abbrev Machine.Move (Store : Type u) (X : Type x) := Label Store × (X × Store)

/-- A finite path with contiguous stores. The first configuration supplies
the control and store before the first logged move. -/
inductive Machine.Path (machine : Machine Store X A) :
    (X × Store) → List (Machine.Move Store X) → (X × Store) → Prop where
  | nil (start : X × Store) : Path machine start [] start
  | cons {x next : X} {s t : Store} {label : Label Store} {log finish}
      (step : machine.Steps x label next) (realizes : label.Realizes s t)
      (tail : Path machine (next, t) log finish) :
      Path machine (x, s) ((label, (next, t)) :: log) finish

/-- Literal visible word of a path log. A visible identity edge remains visible. -/
def Machine.Path.visible (log : List (Machine.Move Store X)) : Trace Store :=
  log.flatMap fun move => move.1.trace

/-- A ranked weak simulation. The relation only inspects controls and its
rank. Every related pair must match steps and returns at every store.

A matched path has the source label's literal visible word. Its endpoint
is related at the new rank. An empty match must strictly decrease the rank,
so an infinite source execution supplies infinitely many target steps. -/
structure Machine.WeakSimulation (p : Machine Store X A) (q : Machine Store Y A) where
  Rank : Type z
  decrease : Rank → Rank → Prop
  wellFounded : WellFounded decrease
  relates : Rank → X → Y → Prop
  step : ∀ ⦃rank x y next label s t⦄, relates rank x y →
    p.Steps x label next → label.Realizes s t →
    ∃ rank' y' log, q.Path (y, s) log (y', t) ∧ Path.visible log = label.trace ∧
      relates rank' next y' ∧ (log = [] → decrease rank' rank)
  returns : ∀ ⦃rank x y a⦄, relates rank x y → p.inspect x = .inl a →
    ∀ s, ∃ y' log, q.Path (y, s) log (y', s) ∧ Path.visible log = [] ∧
      q.inspect y' = .inl a

end Silmaril.Semantics.Brookes.Divergence
