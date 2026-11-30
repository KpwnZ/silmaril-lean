module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Ranked
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Code
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Example18.Entry.Interleaved.FinitePools.Readers
open Example18.Entry.Scheduled (Prefix)
open Example18.Entry.Scheduled.Read (PublicRead FiniteCode namedReaderExpr)
open OpenCall (Program ScalarRel seq overwrite overwrite_domain)

theorem overwrite_read {view : HeapletView} {owners : CallMap} {loc : Location} {read peer : Sparse.Place}
    {t s : Sparse.State} {v w oldT oldS : Sparse.Scalar}
    (oldTarget : t.heap peer.location = some oldT) (oldSource : s.heap peer.location = some oldS)
    (ready : PublicRead view owners loc t s read) :
    PublicRead view owners loc (overwrite t peer.location v) (overwrite s peer.location w) read :=
  ⟨{ ready.store with
    allocatedT := (overwrite_domain oldTarget v read.location).trans ready.store.allocatedT
    allocatedS := (overwrite_domain oldSource w read.location).trans ready.store.allocatedS },
    ready.separate⟩

inductive ReaderNext (rel : ScalarRel) (name : String) (p : Sparse.Place) (argT argS : Source.Result)
    (restT restS : Source.Expr) : Thread → Thread → Prop where
  | same {et es} : ReaderAt rel name p argT argS et es →
      ReaderNext rel name p argT argS restT restS (.inl (seq et restT)) (.inl (seq es restS))
  | done : ReaderNext rel name p argT argS restT restS (.inl restT) (.inl restS)

private theorem prefix_edge {program : Program} {s : Sparse.State} {e out : Source.Expr}
    (pre : Prefix program 1 (.inl e, s) (.inl out, s)) (code : FiniteCode e) :
    Activation.Step program s e (.inl out) s ∧
      ∀ {peer after}, Activation.Step program s e peer after → peer = .inl out ∧ after = s := by
  cases pre with
  | advance check unique tail =>
    cases tail
    refine ⟨Scheduled.Aliases.Read.Termination.finite_covered code check, ?_⟩
    intro peer after step
    have eq := unique (Scheduled.of_activation step)
    cases eq
    exact ⟨rfl, rfl⟩

private theorem reader_edges {programT programS : Program} {name : String} {p : Sparse.Place}
    {argT argS : Source.Result} {restT restS : Source.Expr} {t s : Sparse.State}
    {v w : Sparse.Scalar} {n : Nat}
    (known : name = "f" ∨ name = "g") (rank : n < 4)
    (installedT : programT name = some (Callee.Read.fn p))
    (installedS : programS name = some (Callee.Read.fn p))
    (codeT : FiniteCode restT) (codeS : FiniteCode restS)
    (runningT : restT.toResult = none) (runningS : restS.toResult = none)
    (copyT : n = 2 → p.size = 1 ∧ t.heap p.location = some v ∧ t.blocks.read t.calls p = some t.blocks)
    (copyS : n = 2 → p.size = 1 ∧ s.heap p.location = some w ∧ s.blocks.read s.calls p = some s.blocks) :
    Activation.Step programT t (namedReaderExpr name p argT restT v (n + 1))
      (.inl (namedReaderExpr name p argT restT v n)) t ∧
    (∀ {peer after}, Activation.Step programT t (namedReaderExpr name p argT restT v (n + 1)) peer after →
      peer = .inl (namedReaderExpr name p argT restT v n) ∧ after = t) ∧
    Activation.Step programS s (namedReaderExpr name p argS restS w (n + 1))
      (.inl (namedReaderExpr name p argS restS w n)) s := by
  open Example18.Entry.Scheduled.Aliases.Read in
  obtain ⟨target, unique⟩ := prefix_edge (named_reader_step_of_copy installedT rank runningT copyT)
    (Termination.reader_code known codeT (n + 1))
  exact ⟨target, unique, (prefix_edge (Scheduled.Aliases.Read.named_reader_step_of_copy installedS rank runningS copyS)
    (Scheduled.Aliases.Read.Termination.reader_code known codeS (n + 1))).1⟩

abbrev ReaderAdvance (programT programS : Program) (rel : ScalarRel) (name : String) (p : Sparse.Place)
    (argT argS : Source.Result) (restT restS eT eS : Source.Expr) (t s : Sparse.State) : Prop :=
    ∃ nextT nextS, Activation.Step programT t (seq eT restT) nextT t ∧
      (∀ {peer after}, Activation.Step programT t (seq eT restT) peer after → peer = nextT ∧ after = t) ∧
      Activation.Step programS s (seq eS restS) nextS s ∧
      ReaderNext rel name p argT argS restT restS nextT nextS

theorem reader_next {programT programS : Program} {name : String} {p : Sparse.Place}
    {argT argS : Source.Result} {restT restS eT eS : Source.Expr} {t s : Sparse.State}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {loc : Location}
    (known : name = "f" ∨ name = "g")
    (installedT : programT name = some (Callee.Read.fn p))
    (installedS : programS name = some (Callee.Read.fn p))
    (codeT : FiniteCode restT) (codeS : FiniteCode restS)
    (runningT : restT.toResult = none) (runningS : restS.toResult = none)
    (before : StateRel rel view owners t s) (read : PublicRead view owners loc t s p)
    (current : ReaderAt rel name p argT argS eT eS) :
    ReaderAdvance programT programS rel name p argT argS restT restS eT eS t s := by
  have edges {n : Nat} (rank : n < 4) {v w : Sparse.Scalar}
      (copyT : n = 2 → p.size = 1 ∧ t.heap p.location = some v ∧ t.blocks.read t.calls p = some t.blocks)
      (copyS : n = 2 → p.size = 1 ∧ s.heap p.location = some w ∧ s.blocks.read s.calls p = some s.blocks) :=
    reader_edges (argT := argT) (argS := argS) known rank installedT installedS codeT codeS runningT runningS copyT copyS
  cases current with
  | dispatch =>
    obtain ⟨target, unique, source⟩ := edges (v := .poison) (w := .poison) (n := 3) (by decide)
      (by intro h; cases h) (by intro h; cases h)
    exact ⟨_, _, target, unique, source, .same .copy⟩
  | copy =>
    let place := read.store
    obtain ⟨v, heapT⟩ := Option.isSome_iff_exists.mp place.allocatedT
    obtain ⟨w, heapS, related⟩ := ((before.heap _ place.allocatedT).resolve_right place.writable) v heapT
    obtain ⟨_, treeT, fixedT⟩ := place.treeT
    obtain ⟨_, treeS, fixedS⟩ := place.treeS
    obtain ⟨target, unique, source⟩ := edges (n := 2) (by decide)
      (fun _ => ⟨place.size, heapT, Callee.Read.blocks_read_of_fixed_write place.size treeT fixedT⟩)
      (fun _ => ⟨place.size, heapS, Callee.Read.blocks_read_of_fixed_write place.size treeS fixedS⟩)
    exact ⟨_, _, target, unique, source, .same (.bind related)⟩
  | @bind v w related =>
    obtain ⟨target, unique, source⟩ := edges (v := v) (w := w) (n := 1) (by decide)
      (by intro h; cases h) (by intro h; cases h)
    exact ⟨_, _, target, unique, source, .same (.discard related)⟩
  | @discard v w related =>
    obtain ⟨target, unique, source⟩ := edges (v := v) (w := w) (n := 0) (by decide)
      (by intro h; cases h) (by intro h; cases h)
    exact ⟨_, _, target, unique, source, .done⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers
