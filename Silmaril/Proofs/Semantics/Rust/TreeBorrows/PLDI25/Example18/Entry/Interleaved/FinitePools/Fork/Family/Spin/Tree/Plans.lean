module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site park)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

theorem mask_length (plans : Plans) : (maskPlans plans).length = plans.length := by simp [maskPlans]

theorem pending_view (plans : Plans) (j : Nat) :
    Family.pendingAt (maskPlans plans) (j + 1) = plans[j]?.join.map Plan.shallow := by
  change (maskPlans plans)[j]?.join = _
  rw [maskPlans, List.getElem?_map]
  cases plans[j]? with
  | none => rfl
  | some p => cases p <;> rfl

theorem consume_length (plans : Plans) (j : Nat) (plan : Plan) :
    (consume plans j plan).length = plans.length + 1 := by simp [consume]

theorem consume_parent {plans : Plans} {j : Nat} (plan : Plan) (bound : j < plans.length) :
    (consume plans j plan)[j]? = some plan.parentNext := by
  rw [consume, List.getElem?_append_left (by simpa using bound), List.getElem?_set_self bound]

theorem consume_child (plans : Plans) (j : Nat) (plan : Plan) :
    (consume plans j plan)[plans.length]? = some plan.next := by
  rw [consume, List.getElem?_append_right (by simp)]
  simp

theorem consume_other {plans : Plans} {j k : Nat} (plan : Plan) (old : k < plans.length) (apart : k ≠ j) :
    (consume plans j plan)[k]? = plans[k]? := by
  rw [consume, List.getElem?_append_left (by simpa using old), List.getElem?_set_ne apart.symm]

private theorem sum_replace {xs : List Nat} {j n : Nat} (value : Nat) (found : xs[j]? = some n) :
    (xs.set j value).sum + n = xs.sum + value := by
  induction xs generalizing j with
  | nil => cases j <;> cases found
  | cons a rest ih =>
    cases j with
    | zero =>
      cases Option.some.inj found
      simp [Nat.add_comm, Nat.add_left_comm]
    | succ j =>
      have tail := ih (j := j) found
      simpa [List.set, Nat.add_assoc] using congrArg (a + ·) tail

theorem births_split (plan : Plan) :
    plan.births = (plan.parentNext.map Plan.births).getD 0 + (plan.next.map Plan.births).getD 0 + 1 := by
  cases plan <;> simp [Plan.births, Plan.parentNext, Plan.next]

/-- Consume the birth itself and retain both continuation budgets. -/
theorem consume_births {plans : Plans} {j : Nat} {plan : Plan} (found : plans[j]? = some (some plan)) :
    remaining (consume plans j plan) + 1 = remaining plans := by
  have replaced :
      ((plans.set j plan.parentNext).map (fun p => (p.map Plan.births).getD 0)).sum + plan.births =
        remaining plans + (plan.parentNext.map Plan.births).getD 0 := by
    rw [List.map_set]
    apply sum_replace
    simp [List.getElem?_map, found]
  have budget := births_split plan
  simp only [remaining, consume, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  unfold remaining at replaced
  omega

theorem frames_length {m : PhaseScheduler.Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (rel : Related m site fs plans t s) :
    t.threads.length = fs.length + 1 ∧ s.threads.length = fs.length + 1 := by
  obtain ⟨_, _, _, _, frames, _⟩ := rel.framed
  exact ⟨by simpa only [view, Family.mask_length, List.length_set, park, Concurrent.Pool.replace] using frames.targetLength,
    by simpa only [view, Family.mask_length, List.length_set, park, Concurrent.Pool.replace] using frames.sourceLength⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
