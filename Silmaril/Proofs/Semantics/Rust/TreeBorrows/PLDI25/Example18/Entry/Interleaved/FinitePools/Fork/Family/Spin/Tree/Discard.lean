module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Append

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools (Footprint)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

private theorem discard_primitive (program : OpenCall.Program) (s : Sparse.State) (e : Source.Expr) :
    Source.PrimStep (Allocation.Head program) (Plan.discard e) s e s [] :=
  ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind rfl))⟩

private theorem discard_step (program : OpenCall.Program) (s : Sparse.State) (e : Source.Expr) :
    Scheduled.Step program s (Plan.discard e) (asThread e) s := by
  obtain ⟨k, atFocus, result, input, output, rule⟩ := discard_primitive program s e
  exact ⟨_, ⟨k, atFocus, result, input, output, Or.inl rule⟩, rfl⟩

theorem discard_selected {program : OpenCall.Program} {p : Pool} {i : Nat} {e : Source.Expr}
    (found : p.threads[i]? = some (.inl (Plan.discard e))) :
    Step program p i [] (p.replace i (asThread e) p.state) :=
  empty_step_iff.mpr (.run found (discard_step program p.state e))

theorem discard_selected_inv {program : OpenCall.Program} {p q : Pool} {i : Nat} {e : Source.Expr}
    {spawned : List Source.Expr} (found : p.threads[i]? = some (.inl (Plan.discard e)))
    (actual : Step program p i spawned q) :
    spawned = [] ∧ q = p.replace i (asThread e) p.state := by
  have ready : Example18.Entry.Scheduled.Step program p.state (Plan.discard e) (asThread e) p.state :=
    discard_step program p.state e
  have empty := Finite.empty_of_ready found ⟨_, _, ready⟩ actual
  subst spawned
  cases empty_step_iff.mp actual with
  | run selected one =>
    cases Sum.inl.inj (Option.some.inj (found.symm.trans selected))
    obtain ⟨out, edge, rfl⟩ := one
    cases Example18.Entry.Scheduled.primitive_unique (discard_primitive program p.state e) edge
    exact ⟨rfl, rfl⟩

theorem match_discard {m : PhaseScheduler.Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (rel : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (target : t.threads[j + 1]? = some (.inl (Plan.discard plan.target)))
    (source : s.threads[j + 1]? = some (.inl (Plan.discard plan.source)))
    (actual : Step (installed m site).targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step (installed m site).sourceProgram s (j + 1) [] s' ∧ Related m site fs plans t' s' ∧
        (t'.threads[j + 1]? = some (.inl plan.target) ∧ s'.threads[j + 1]? = some (.inl plan.source)) ∧
        (t'.state = t.state ∧ s'.state = s.state) := by
  have notLoop : j + 1 ≠ site.peer + 1 := by
    intro eq
    rw [Nat.succ.inj eq, rel.loopOrdinary] at atPlan
    cases atPlan
  have boundT := (List.getElem?_eq_some_iff.mp target).1
  have boundS := (List.getElem?_eq_some_iff.mp source).1
  obtain ⟨rfl, rfl⟩ := discard_selected_inv target actual
  have keepT := view_replace_pending site plans t atPlan notLoop boundT (asThread plan.target)
  have keepS := view_replace_pending site plans s atPlan notLoop boundS (asThread plan.source)
  let nextT := t.replace (j + 1) (asThread plan.target) t.state
  let nextS := s.replace (j + 1) (asThread plan.source) s.state
  have readyT : nextT.threads[j + 1]? = some (.inl plan.target) := List.getElem?_set_self boundT
  have readyS : nextS.threads[j + 1]? = some (.inl plan.source) := List.getElem?_set_self boundS
  refine ⟨rfl, List.length_set, nextS, discard_selected source,
    ⟨rel.length, ?_, rel.loopPlace, rel.loopOrdinary, ?_, ?_⟩, ⟨readyT, readyS⟩, ⟨rfl, rfl⟩⟩
  · rw [keepT, keepS]
    exact rel.framed
  · simp only [nextS, Concurrent.Pool.replace, List.getElem?_set_ne notLoop]
    exact rel.loop
  · intro k other found
    have cert := rel.atPending found
    refine ⟨cert.certified, cert.footprint, ?_⟩
    by_cases same : k = j
    · subst k
      cases Option.some.inj (Option.some.inj (found.symm.trans atPlan))
      exact .inl ⟨readyT, readyS⟩
    · have apart : j + 1 ≠ k + 1 := fun eq => same (Nat.succ.inj eq.symm)
      simp only [nextS, Concurrent.Pool.replace, List.getElem?_set_ne apart]
      exact cert.code

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
