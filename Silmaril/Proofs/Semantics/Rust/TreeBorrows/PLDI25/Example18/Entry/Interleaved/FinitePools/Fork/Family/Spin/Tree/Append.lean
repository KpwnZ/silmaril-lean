module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Plans

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site park)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

theorem append_length (p : Pool) (i : Nat) (next : Thread) (child : Source.Expr) :
    (replaceAndAppend p i next p.state [child]).threads.length = p.threads.length + 1 := by
  simp [replaceAndAppend, Concurrent.Pool.replace]

theorem append_child (p : Pool) (i : Nat) (next : Thread) (child : Source.Expr) :
    (replaceAndAppend p i next p.state [child]).threads[p.threads.length]? = some (asThread child) := by
  rw [replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_right (by simp)]
  simp

/-- Appending a pending child uses its physical expression and hides it only
in the finite matching view. The old positions and shared state coincide. -/
theorem view_append (site : Site) (plans : Plans) (plan : Plan) (p : Pool) (j : Nat) (next : Thread)
    (child : Source.Expr) (length : p.threads.length = plans.length + 1)
    (loopBound : site.peer + 1 < p.threads.length) (apart : j + 1 ≠ site.peer + 1) :
    view site (consume plans j plan) (replaceAndAppend p (j + 1) next p.state [child]) =
      replaceAndAppend (view site plans p) (j + 1) next p.state
        [if plan.next.isSome then .val [] else child] := by
  rw [view, park_append site p apart loopBound]
  let q := park site p
  let childView : Source.Expr := if plan.next.isSome then .val [] else child
  have len : q.threads.length = plans.length + 1 := (park_length ..).trans length
  have oldLen : (Family.mask (maskPlans plans) q).threads.length = q.threads.length := Family.mask_length ..
  suffices same :
      (Family.mask (maskPlans (consume plans j plan))
        (replaceAndAppend q (j + 1) next q.state [child])).threads =
      (replaceAndAppend (Family.mask (maskPlans plans) q) (j + 1) next q.state [childView]).threads by
    exact congrArg (fun ts => (⟨ts, p.state⟩ : Pool)) same
  apply List.ext_getElem?
  intro i
  by_cases old : i < q.threads.length
  · have old' : i < (Family.mask (maskPlans plans) q).threads.length := oldLen.symm ▸ old
    rw [Family.mask_lookup]
    simp only [replaceAndAppend, Concurrent.Pool.replace, List.map_singleton]
    rw [List.getElem?_append_left (by simpa using old), List.getElem?_append_left (by simpa using old')]
    by_cases selected : i = j + 1
    · subst i
      have jBound : j < plans.length := by omega
      rw [List.getElem?_set_self old, List.getElem?_set_self old', pending_view, consume_parent _ jBound]
      rfl
    · rw [List.getElem?_set_ne (Ne.symm selected), List.getElem?_set_ne (Ne.symm selected), Family.mask_lookup]
      have same : Family.pendingAt (maskPlans (consume plans j plan)) i =
          Family.pendingAt (maskPlans plans) i := by
        cases i with
        | zero => rfl
        | succ k =>
          rw [pending_view, pending_view, consume_other _ (by omega) (by omega)]
      rw [same]
  · by_cases born : i = q.threads.length
    · subst i
      rw [Family.mask_lookup, append_child]
      have found := append_child (Family.mask (maskPlans plans) q) (j + 1) next childView
      rw [oldLen] at found
      have found' : (replaceAndAppend (Family.mask (maskPlans plans) q) (j + 1) next q.state
          [childView]).threads[q.threads.length]? = some (asThread childView) := found
      rw [found', len, pending_view, consume_child]
      cases h : plan.next <;> simp [childView, h, asThread] <;> rfl
    · have past : q.threads.length + 1 ≤ i := by omega
      rw [List.getElem?_eq_none (by rw [Family.mask_length, append_length]; exact past),
        List.getElem?_eq_none (by simpa [replaceAndAppend, Concurrent.Pool.replace, Family.mask_length] using past)]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
