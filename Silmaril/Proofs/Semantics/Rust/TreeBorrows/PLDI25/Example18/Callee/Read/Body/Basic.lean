module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read
open Entry.Scheduled (Step Head)
open Entry.Scheduled.Read (FiniteCode FiniteCodeAt PublicRead)
open OpenCall (Program ScalarRel Function callExpr seq)

theorem codeAt {reads writes : Sparse.Place → Prop} {rel : ScalarRel} {t s : Source.Expr}
    {depth nested : Bool} (related : BodyAt reads writes rel depth t s) (admits : depth = true → nested = true) :
    FiniteCodeAt nested t ∧ FiniteCodeAt nested s := by
  induction related with
  | ret _ => exact ⟨trivial, trivial⟩
  | read _ _ ih | discard _ _ ih => exact ⟨⟨trivial, (ih admits).1⟩, ⟨trivial, (ih admits).2⟩⟩
  | last _ | bind _ => exact ⟨⟨trivial, rfl⟩, ⟨trivial, rfl⟩⟩
  | store _ _ _ ih => exact ⟨⟨⟨trivial, trivial⟩, (ih admits).1⟩, ⟨⟨trivial, trivial⟩, (ih admits).2⟩⟩
  | stored _ ih => exact ⟨⟨trivial, (ih admits).1⟩, ⟨trivial, (ih admits).2⟩⟩
  | invoke _ =>
    have enabled := admits rfl
    subst nested
    exact ⟨⟨⟨Or.inr rfl, rfl⟩, rfl⟩, ⟨⟨Or.inr rfl, rfl⟩, rfl⟩⟩
  | child _ ih =>
    obtain ⟨t, s⟩ := ih (by intro impossible; cases impossible)
    exact ⟨⟨t, rfl⟩, ⟨s, rfl⟩⟩

theorem code {reads writes : Sparse.Place → Prop} {rel : ScalarRel} {t s : Source.Expr}
    (related : BodyUsing reads writes rel t s) : FiniteCode t ∧ FiniteCode s :=
  codeAt related id

theorem compiled {allowed writes : Sparse.Place → Prop} {rel : ScalarRel}
    {before : List Sparse.Place} {last : Sparse.Place}
    (earlier : ∀ p ∈ before, allowed p) (final : allowed last) :
    BodyUsing allowed writes rel (readBody before last) (readBody before last) := by
  induction before with
  | nil => exact .last final
  | cons p tail ih =>
    exact .read (earlier p (by simp)) (ih (fun q mem => earlier q (List.mem_cons_of_mem _ mem)))

theorem applied (before : List Sparse.Place) (last : Sparse.Place) (arg : Source.Result) :
    (readFunction before last).apply arg = readBody before last := by
  induction before with
  | nil => simp [readFunction, readBody, OpenCall.Function.apply, body, Expr.subst]
  | cons p tail ih =>
    change (seq (.copy (.place p)) (readBody tail last)).subst "argument" arg =
      seq (.copy (.place p)) (readBody tail last)
    change (readBody tail last).subst "argument" arg = readBody tail last at ih
    simp [seq, Expr.subst, ih]

theorem certificate {target source : Program} {name : String} {allowed : Sparse.Place → Prop}
    {rel : ScalarRel} {before : List Sparse.Place} {last : Sparse.Place}
    (atT : target name = some (readFunction before last))
    (atS : source name = some (readFunction before last))
    (earlier : ∀ p ∈ before, allowed p) (final : allowed last) :
    CallCertificate target source name allowed rel where
  installed := ⟨_, atS⟩
  related fn found := by
    rw [atS] at found
    cases found
    refine ⟨_, atT, fun a b => ?_⟩
    rw [applied, applied]
    exact compiled earlier final

theorem read_values {rel : ScalarRel} {view : HeapletView} {owners : CallMap}
    {loc : Location} {t s : Sparse.State} {p : Sparse.Place}
    (state : StateRel rel view owners t s) (site : PublicRead view owners loc t s p) :
    ∃ v w, rel v w ∧ Source.readMem t.heap p.location.1 p.location.2 p.size = some [v] ∧
      Source.readMem s.heap p.location.1 p.location.2 p.size = some [w] ∧
      t.blocks.read t.calls p = some t.blocks ∧ s.blocks.read s.calls p = some s.blocks := by
  let permit := site.store
  obtain ⟨v, heapT⟩ := Option.isSome_iff_exists.mp permit.allocatedT
  obtain ⟨w, heapS, related⟩ := ((state.heap _ permit.allocatedT).resolve_right permit.writable) v heapT
  obtain ⟨_, treeT, fixedT⟩ := permit.treeT
  obtain ⟨_, treeS, fixedS⟩ := permit.treeS
  exact ⟨v, w, related, by simp [Source.readMem, permit.size, heapT],
    by simp [Source.readMem, permit.size, heapS],
    blocks_read_of_fixed_write permit.size treeT fixedT, blocks_read_of_fixed_write permit.size treeS fixedS⟩

theorem checkedAt {nested : Bool} {program : Program} {s s' : Sparse.State} {e out : Source.Expr}
    (primitive : Source.PrimStep (Entry.Allocation.Head program) e s out s' [])
    (admitted : FiniteCodeAt nested e) :
    Step program s e (asThread out) s' ∧ Activation.Step program s e (asThread out) s' ∧
      ∀ {next after}, Step program s e next after → next = asThread out ∧ after = s' := by
  obtain ⟨k, a, b, h, j, rule⟩ := primitive
  have planned : Step program s e (asThread out) s' := ⟨_, ⟨k, a, b, h, j, .inl rule⟩, rfl⟩
  refine ⟨planned, Entry.Scheduled.Read.finite_coveredAt admitted planned, ?_⟩
  intro next after actual
  obtain ⟨_, step, rfl⟩ := actual
  cases Entry.Scheduled.primitive_unique ⟨k, a, b, h, j, rule⟩ step
  exact ⟨rfl, rfl⟩

theorem checked {program : Program} {s s' : Sparse.State} {e out : Source.Expr}
    (primitive : Source.PrimStep (Entry.Allocation.Head program) e s out s' [])
    (admitted : FiniteCode e) :
    Step program s e (asThread out) s' ∧ Activation.Step program s e (asThread out) s' ∧
      ∀ {next after}, Step program s e next after → next = asThread out ∧ after = s' :=
  checkedAt primitive admitted

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body
