module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
public import Silmaril.Semantics.Brookes.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation

open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

universe u v w x y

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x} {Y : Type y}
variable {p : Machine Store X A} {q : Machine Store Y B}

theorem path_append {start middle finish : X × Store} {left right : List (Machine.Move Store X)}
    (hl : p.Path start left middle) (hr : p.Path middle right finish) :
    p.Path start (left ++ right) finish := by
  induction hl with
  | nil => exact hr
  | cons hs he _ ih => exact .cons hs he (ih hr)

theorem path_map {start finish : X × Store} {log : List (Machine.Move Store X)}
    (h : p.Path start log finish) (f : X → Y)
    (step : ∀ ⦃x label next⦄, p.Steps x label next → q.Steps (f x) label (f next)) :
    q.Path (f start.1, start.2) (log.map fun m => (m.1, (f m.2.1, m.2.2)))
      (f finish.1, finish.2) := by
  induction h with
  | nil => exact .nil _
  | cons hs he _ ih => exact .cons (step hs) he ih

theorem visible_append (left right : List (Machine.Move Store X)) :
    Machine.Path.visible (left ++ right) = Machine.Path.visible left ++ Machine.Path.visible right :=
  List.flatMap_append

theorem visible_map (f : X → Y) (log : List (Machine.Move Store X)) :
    Machine.Path.visible (log.map fun m => (m.1, (f m.2.1, m.2.2))) = Machine.Path.visible log := by
  induction log with
  | nil => rfl
  | cons move log ih =>
    change move.1.trace ++ Machine.Path.visible _ = move.1.trace ++ Machine.Path.visible log
    rw [ih]

@[expose] def edges (s : Store) : List (Machine.Move Store X) → Trace Store
  | [] => []
  | (_, (_, t)) :: tail => (s, t) :: edges t tail

theorem path_runs {start finish : X × Store} {log : List (Machine.Move Store X)}
    (h : p.Path start log finish) : Runs start.2 (edges start.2 log) finish.2 := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ ih => exact .cons ih

theorem path_finishes {start finish : X × Store} {log : List (Machine.Move Store X)}
    {trace : Trace Store} {a : A} (h : p.Path start log finish)
    (tail : p.Finishes finish.1 trace a) :
    p.Finishes start.1 (edges start.2 log ++ trace) a := by
  induction h with
  | nil => exact tail
  | cons hs he _ ih => exact .step hs he (ih tail)

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation
