module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Pool

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
open OpenCall (Program)

theorem unpack_pack (a : Slot) : unpack (pack a) = a := by
  obtain ⟨thread, s⟩ := a
  cases thread <;> rfl

theorem pack_unpack (a : PackedThread) : pack (unpack a) = a := by cases a <;> rfl

theorem pack_local {program : Program} {n : Nat} {first last : Thread} {s s' : Sparse.State}
    (run : Concurrent.LocalSteps (Activation.Step program) n first s last s') :
    Concurrent.LocalSteps (PackedStep program) n (pack (first, s)) () (pack (last, s')) () := by
  induction run with
  | refl => exact .refl
  | cons edge _ ih => exact .cons ⟨_, _, edge, rfl⟩ ih

theorem unpack_local {program : Program} {n : Nat} {first last : PackedThread} {a b : Unit}
    (run : Concurrent.LocalSteps (PackedStep program) n first a last b) :
    Concurrent.LocalSteps (Activation.Step program) n (unpack first).1 (unpack first).2
      (unpack last).1 (unpack last).2 := by
  induction run with
  | refl => exact .refl
  | cons edge _ ih =>
    obtain ⟨e, s, step, rfl⟩ := edge
    rw [unpack_pack] at ih
    exact .cons step ih

private theorem singleton_run {Expr Value State : Type} {step : Concurrent.Step Expr Value State}
    {p q : Concurrent.Pool Expr Value State} {schedule : List Nat}
    (run : Concurrent.PoolSteps step p schedule q) {first : Concurrent.Thread Expr Value}
    (one : p.threads = [first]) :
    ∃ last, q.threads = [last] ∧ schedule = List.replicate schedule.length 0 ∧
      Concurrent.LocalSteps step schedule.length first p.state last q.state := by
  induction run generalizing first with
  | refl => exact ⟨first, one, rfl, .refl⟩
  | @cons p mid last i rest h _ ih =>
    cases h with
    | @run e next s found edge =>
      rw [one] at found
      cases i with
      | zero =>
        have same : first = .inl e := by simpa using found
        subst first
        have atMid : (p.replace 0 next s).threads = [next] := by simp [Concurrent.Pool.replace, one]
        obtain ⟨lastSlot, single, order, steps⟩ := ih atMid
        exact ⟨lastSlot, single, congrArg (0 :: ·) order, .cons edge steps⟩
      | succ i => simp at found

theorem pack_steps {program : Program} {first : Slot} {schedule : List Nat} {last : Pool}
    (run : Concurrent.PoolSteps (Activation.Step program) (runtimePool first) schedule last) :
    ∃ after : Slot, last = runtimePool after ∧
      Concurrent.PoolSteps (PackedStep program) (packedPool first) schedule (packedPool after) := by
  obtain ⟨thread, shape, order, localRun⟩ := singleton_run run rfl
  let a : Slot := (thread, last.state)
  have equal : last = runtimePool a := by cases last; cases shape; rfl
  exact ⟨a, equal, order ▸ (pack_local localRun).toPool (i := 0) (pool := packedPool first) rfl⟩

theorem unpack_steps {program : Program} {first : Slot} {schedule : List Nat} {last : PackedPool}
    (run : Concurrent.PoolSteps (PackedStep program) (packedPool first) schedule last) :
    ∃ after : Slot, last = packedPool after ∧
      Concurrent.PoolSteps (Activation.Step program) (runtimePool first) schedule (runtimePool after) := by
  obtain ⟨thread, shape, order, localRun⟩ := singleton_run run rfl
  have equal : last = packedPool (unpack thread) := by
    cases last with
    | mk slots unitState =>
      cases unitState
      change slots = [thread] at shape
      subst slots
      simp [packedPool, pack_unpack]
  have unpacked := unpack_local localRun
  rw [unpack_pack] at unpacked
  exact ⟨unpack thread, equal, order ▸ unpacked.toPool (i := 0) (pool := runtimePool first) rfl⟩

theorem pack_safe {program : Program} {first : Slot}
    (safe : Concurrent.PoolSafe (Activation.Step program) (runtimePool first)) :
    Concurrent.PoolSafe (PackedStep program) (packedPool first) := by
  intro schedule last run i e lookup
  obtain ⟨after, rfl, physical⟩ := unpack_steps run
  cases i with
  | zero =>
    have h : pack after = .inl e := by simpa [packedPool] using lookup
    have atSource : after = (.inl e.1, e.2) := by rw [← unpack_pack after, h]; rfl
    subst after
    obtain ⟨next, s, step⟩ := safe physical (i := 0) rfl
    exact ⟨pack (next, s), (), ⟨next, s, step, rfl⟩⟩
  | succ i => simp [packedPool] at lookup

theorem unpack_safe {program : Program} {first : Slot}
    (safe : Concurrent.PoolSafe (PackedStep program) (packedPool first)) :
    Concurrent.PoolSafe (Activation.Step program) (runtimePool first) := by
  intro schedule last run i e lookup
  obtain ⟨after, rfl, packed⟩ := pack_steps run
  cases i with
  | zero =>
    have h : after.1 = .inl e := by simpa [runtimePool] using lookup
    have atPacked : (packedPool after).threads[0]? = some (.inl (e, after.2)) := by
      simp [packedPool, pack, h]
    obtain ⟨_, _, next, s, step, _⟩ := safe packed atPacked
    exact ⟨next, s, step⟩
  | succ i => simp [runtimePool] at lookup

private theorem runtime_injective : Function.Injective runtimePool := by
  intro a b h
  have sameThread := congrArg Concurrent.Pool.threads h
  have sameState := congrArg Concurrent.Pool.state h
  exact Prod.ext (List.cons.inj sameThread).1 sameState

private theorem packed_injective : Function.Injective packedPool := by
  intro a b h
  have same := (List.cons.inj (congrArg Concurrent.Pool.threads h)).1
  rw [← unpack_pack a, ← unpack_pack b, same]

private theorem active_iff (a : Slot) (i : Nat) :
    (packedPool a).Active i ↔ (runtimePool a).Active i := by
  obtain ⟨thread, state⟩ := a
  cases thread <;> cases i <;> simp [Concurrent.Pool.Active, runtimePool, packedPool, pack]

private theorem transfer_fair {Expr₁ Val₁ State₁ Expr₂ Val₂ State₂ : Type}
    {step₁ : Concurrent.Step Expr₁ Val₁ State₁} {step₂ : Concurrent.Step Expr₂ Val₂ State₂}
    {original : Slot → Concurrent.Pool Expr₁ Val₁ State₁} {converted : Slot → Concurrent.Pool Expr₂ Val₂ State₂}
    (injective : Function.Injective original)
    (active : ∀ a i, (converted a).Active i → (original a).Active i)
    (convert : ∀ {a schedule p}, Concurrent.PoolSteps step₁ (original a) schedule p →
      ∃ b, p = original b ∧ Concurrent.PoolSteps step₂ (converted a) schedule (converted b))
    {first : Slot} (fair : Concurrent.FairDiverges step₁ (original first)) :
    Concurrent.FairDiverges step₂ (converted first) := by
  classical
  obtain ⟨run, fair⟩ := fair
  have shape (n : Nat) : ∃ a, run.pool n = original a := by
    induction n with
    | zero => exact ⟨first, run.start⟩
    | succ n ih =>
      obtain ⟨a, h⟩ := ih
      have one := run.steps n
      rw [h] at one
      obtain ⟨b, eq, _⟩ := convert one
      exact ⟨b, eq⟩
  let atSlot (n : Nat) := (shape n).choose
  have atPool (n : Nat) : run.pool n = original (atSlot n) := (shape n).choose_spec
  refine ⟨⟨fun n => converted (atSlot n), run.schedule, ?_, ?_, run.nonempty⟩, ?_⟩
  · exact congrArg converted (injective ((atPool 0).symm.trans run.start))
  · intro n
    have one := run.steps n
    rw [atPool n] at one
    obtain ⟨b, eq, connected⟩ := convert one
    have same := injective (eq.symm.trans (atPool (n + 1)))
    rwa [same] at connected
  · intro n i h
    apply fair n i
    rw [atPool n]
    exact active _ _ h

theorem pack_fair {program : Program} {first : Slot}
    (run : Concurrent.FairDiverges (Activation.Step program) (runtimePool first)) :
    Concurrent.FairDiverges (PackedStep program) (packedPool first) :=
  transfer_fair runtime_injective (fun a i => (active_iff a i).mp) (fun h => pack_steps h) run

theorem unpack_fair {program : Program} {first : Slot}
    (run : Concurrent.FairDiverges (PackedStep program) (packedPool first)) :
    Concurrent.FairDiverges (Activation.Step program) (runtimePool first) :=
  transfer_fair packed_injective (fun a i => (active_iff a i).mpr) (fun h => unpack_steps h) run

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Pool
