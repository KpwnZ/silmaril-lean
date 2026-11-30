module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryTables

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family (Plans mask pendingAt)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site park)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry
open Concurrent (PoolStep PoolSteps PoolSafe)
open PhaseScheduler (Model runtimePool)

theorem ordinary_lookup {site : Site} {plans : Plans} {p : Pool} {i : Nat}
    (visible : pendingAt plans i = none) (apart : i ≠ site.peer + 1) :
    (mask plans (park site p)).threads[i]? = p.threads[i]? :=
  (Family.mask_visible _ visible).trans (park_other _ _ apart)

theorem running_view {site : Site} {plans : Plans} {p : Pool} {i : Nat} {e : Source.Expr}
    (found : (mask plans (park site p)).threads[i]? = some (.inl e)) :
    pendingAt plans i = none ∧ i ≠ site.peer + 1 ∧ p.threads[i]? = some (.inl e) := by
  have visible := Family.visible_of_running found
  have apart : i ≠ site.peer + 1 := by
    intro eq
    subst i
    have live := (Family.mask_visible _ visible).symm.trans found
    have bound := (List.getElem?_eq_some_iff.mp live).1
    rw [park_length] at bound
    rw [park_self site bound] at live
    cases live
  exact ⟨visible, apart, (ordinary_lookup visible apart).symm.trans found⟩

theorem ordinary_replace {site : Site} {plans : Plans} (p : Pool) {i : Nat}
    (visible : pendingAt plans i = none) (apart : i ≠ site.peer + 1) (next : Thread) (s : Sparse.State) :
    mask plans (park site (p.replace i next s)) = (mask plans (park site p)).replace i next s := by
  rw [park_replace, Family.mask_replace _ visible]
  simp [apart]

/-- Replay a finite schedule of the finite view on the original growing
runtime at the same indices and with the same actual shared states. -/
theorem replay {program : OpenCall.Program} {site : Site} {plans : Plans} {p q : Pool}
    {schedule : List Nat} {v : Sparse.Scalar} (free : program "spin" = none)
    (run : PoolSteps (Scheduled.Step program) (mask plans (park site p)) schedule q) :
    ∃ last, Finite.Steps (Readers.Loop.install program site.place v) p schedule last ∧
      q = mask plans (park site last) := by
  induction schedule generalizing p q with
  | nil =>
    cases run
    exact ⟨p, .refl, rfl⟩
  | cons i rest ih =>
    cases run with
    | cons edge tail =>
      cases edge with
      | @run e next state found step =>
        obtain ⟨visible, apart, actual⟩ := running_view found
        rw [← ordinary_replace _ visible apart] at tail
        obtain ⟨last, run', endpoint⟩ := ih tail
        exact ⟨last, .cons (empty_step_iff.mpr (.run actual (install_step free step))) run', endpoint⟩

theorem view_safe {m : Model} {site : Site} {plans : Plans} {s : Pool}
    (programs : Programs m site) (safe : Finite.Safe (installed m site).sourceProgram s)
    (grammar : SourceGrammar m (mask plans (park site s))) :
    PoolSafe (Scheduled.Step m.sourceProgram) (mask plans (park site s)) := by
  intro _ _ run i e found
  have admitted := (transport_suffix programs.caller grammar run).2 found
  obtain ⟨last, actual, rfl⟩ := replay programs.sourceFree run
  obtain ⟨_, _, atReal⟩ := running_view found
  obtain ⟨spawn, next, edge⟩ := safe actual atReal
  have empty := Finite.empty_of_continuation atReal admitted edge
  subst spawn
  cases empty_step_iff.mp edge with
  | run found' step =>
    cases Option.some.inj (atReal.symm.trans found')
    exact ⟨_, _, remove_step_of_continuation admitted step⟩

/-- Actual reachable source safety implies singleton Activation safety at
the admitted caller continuation, with all other physical slots left in place
during replay. -/
theorem caller_safe {m : Model} {site : Site} {plans : Plans} {s : Pool}
    {thread : Thread} (programs : Programs m site)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (grammar : SourceGrammar m (mask plans (park site s)))
    (found : s.threads[0]? = some thread) :
    PoolSafe (Activation.Step m.sourceProgram) (runtimePool (thread, s.state)) :=
  project_safe ((ordinary_lookup (plans := plans) (site := site) rfl (Nat.zero_ne_add_one _)).trans found)
    (source_handoff_safe programs.caller .refl grammar (view_safe programs safe grammar))

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry
