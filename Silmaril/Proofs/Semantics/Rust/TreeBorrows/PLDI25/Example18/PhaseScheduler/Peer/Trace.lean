module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Trace.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Trace

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open OpenCall (Program overwrite)

private theorem read_away {s : Sparse.State} {loc : Location} {value : Sparse.Scalar}
    {b : Block} (separate : loc.1 ≠ b) (off : Int) (n : Nat) :
    Source.readMem (overwrite s loc value).heap b off n = Source.readMem s.heap b off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    have ne : (b, off) ≠ loc := fun h => separate (congrArg Prod.fst h).symm
    simp only [Source.readMem]
    rw [ih]
    simp only [overwrite, ite_eq_right ne]

private theorem borrow_away {blocks blocks' : Sparse.Blocks} {calls : List CallId}
    {cell : Sparse.Place} {b : Block} (separate : b ≠ cell.location.1)
    (read : blocks.read calls cell = some blocks') : blocks' b = blocks b := by
  cases found : blocks cell.location.1 with
  | none => simp [Sparse.Blocks.read, found] at read
  | some items =>
    simp only [Sparse.Blocks.read, found] at read
    change (if (items.map Sparse.Item.info).any (fun info => info.tag == cell.tag) then
      (do
        let next ← items.mapM (fun item =>
          item.read calls (Sparse.tagPath (items.map Sparse.Item.info) cell.tag) cell.offsets)
        pure (fun k => if k = cell.location.1 then some next else blocks k))
      else none) = some blocks' at read
    split at read
    · cases access : items.mapM (fun item =>
          item.read calls (Sparse.tagPath (items.map Sparse.Item.info) cell.tag) cell.offsets) with
      | none => simp [access] at read
      | some next =>
        have same : (fun k => if k = cell.location.1 then some next else blocks k) = blocks' := by
          simpa [access] using read
        rw [← same]
        simp [separate]
    · cases read

private theorem overwrite_comm {s : Sparse.State} {a b : Location} {v w : Sparse.Scalar}
    (ne : a ≠ b) :
    overwrite (overwrite s a v) b w = overwrite (overwrite s b w) a v := by
  have eq : (overwrite (overwrite s a v) b w).heap = (overwrite (overwrite s b w) a v).heap := by
    funext l
    by_cases h : l = a
    · subst l
      simp [overwrite, ne]
    · simp [overwrite, h]
  cases s
  simp only [overwrite] at eq ⊢
  rw [eq]

private theorem head {program : Program} {cell : Sparse.Place} {loc peer : Location}
    {value : Sparse.Scalar} {s s' : Sparse.State} {e e' : Source.Expr}
    (localBlock : peer.1 ≠ cell.location.1) (protectedBlock : peer.1 ≠ loc.1)
    (step : Activation.TraceHead program cell loc e s e' s' []) :
    Activation.TraceHead program cell loc e (overwrite s peer value) e'
      (overwrite s' peer value) [] ∧ s'.heap peer = s.heap peer ∧
    s'.blocks peer.1 = s.blocks peer.1 ∧ s'.calls = s.calls := by
  cases step with
  | copy h =>
    cases h with
    | copyPositive size read borrow =>
      exact ⟨.copy (.copyPositive size ((read_away localBlock _ _).trans read) borrow), rfl, borrow_away localBlock borrow, rfl⟩
    | copyZero size read =>
      exact ⟨.copy (.copyZero size ((read_away localBlock _ _).trans read)), rfl, rfl, rfl⟩
  | deref => exact ⟨.deref, rfl, rfl, rfl⟩
  | bind result => exact ⟨.bind result, rfl, rfl, rfl⟩
  | @write _ _ place scalar atLoc h =>
    cases h with
    | pure pure => cases pure
    | write size allocated tree access =>
      rename_i base updated
      have ne : peer ≠ place.location := fun h => protectedBlock (congrArg Prod.fst (h.trans atLoc))
      have before : (overwrite s peer value).heap place.location = s.heap place.location := by
        simp [overwrite, Ne.symm ne]
      have comm := congrArg (fun next => { next with blocks := replaceBlock s.blocks place.location.1 updated })
        (overwrite_comm (s := s) (v := scalar) (w := value) (Ne.symm ne))
      have block : peer.1 ≠ place.location.1 :=
        fun h => protectedBlock (h.trans (congrArg Prod.fst atLoc))
      refine ⟨.write atLoc ?_, by simp [overwrite, ne], by simp [replaceBlock, block], rfl⟩
      rw [show overwrite { overwrite s place.location scalar with
        blocks := replaceBlock s.blocks place.location.1 updated } peer value = _ from comm]
      exact .write size (before.trans allocated) tree access

private theorem step {program : Program} {cell : Sparse.Place} {loc peer : Location}
    {value : Sparse.Scalar} {s s' : Sparse.State} {e : Source.Expr} {next : Thread}
    (localBlock : peer.1 ≠ cell.location.1) (protectedBlock : peer.1 ≠ loc.1)
    (edge : Activation.TraceStep program cell loc s e next s') :
    Activation.TraceStep program cell loc (overwrite s peer value) e next (overwrite s' peer value) ∧
      s'.heap peer = s.heap peer ∧ s'.blocks peer.1 = s.blocks peer.1 ∧ s'.calls = s.calls := by
  obtain ⟨out, ⟨frames, input, output, filledIn, filledOut, rule⟩, nextEq⟩ := edge
  obtain ⟨updated, kept⟩ := head localBlock protectedBlock (value := value) rule
  exact ⟨⟨out, ⟨frames, input, output, filledIn, filledOut, updated⟩, nextEq⟩, kept⟩

theorem run {program : Program} {cell : Sparse.Place} {loc peer : Location}
    (value : Sparse.Scalar) {s s' : Sparse.State} {first last : Thread} {n : Nat}
    (localBlock : peer.1 ≠ cell.location.1) (protectedBlock : peer.1 ≠ loc.1)
    (steps : Concurrent.LocalSteps (Activation.TraceStep program cell loc) n first s last s') :
    Concurrent.LocalSteps (Activation.TraceStep program cell loc) n first (overwrite s peer value)
      last (overwrite s' peer value) ∧ s'.heap peer = s.heap peer ∧
      s'.blocks peer.1 = s.blocks peer.1 ∧ s'.calls = s.calls := by
  induction steps with
  | refl => exact ⟨.refl, rfl, rfl, rfl⟩
  | cons first _ ih =>
    obtain ⟨lifted, heap, blocks, calls⟩ := step localBlock protectedBlock first
    obtain ⟨run, heap', blocks', calls'⟩ := ih
    exact ⟨.cons lifted run, heap'.trans heap, blocks'.trans blocks, calls'.trans calls⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Trace
