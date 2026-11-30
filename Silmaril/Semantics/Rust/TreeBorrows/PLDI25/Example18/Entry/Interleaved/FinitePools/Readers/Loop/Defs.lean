module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop

open OpenCall (Program Function callExpr seq)
open PhaseScheduler (Model)
open Scheduled.Read (FiniteCodeAt)

/-- The loop is a recursive closed call, followed by a public scalar store
and the discard of its poison. There are no forks or loop-specific rules. -/
@[expose] def call : Source.Expr := callExpr "spin" (.val [])

@[expose] def body (p : Sparse.Place) (v : Sparse.Scalar) : Source.Expr :=
  seq (Callee.store p v) call

@[expose] def discard : Source.Expr := seq (.val [.poison]) call

@[expose] def fn (p : Sparse.Place) (v : Sparse.Scalar) : Function := ⟨"unused", body p v⟩

@[expose] def install (program : Program) (p : Sparse.Place) (v : Sparse.Scalar) : Program :=
  fun name => if name = "spin" then some (fn p v) else program name

structure Tables (m : Model) (p : Sparse.Place) (v w : Sparse.Scalar) : Prop where
  target : m.targetProgram "spin" = some (fn p v)
  source : m.sourceProgram "spin" = some (fn p w)
  values : m.scalarRel v w

/-- Ordinary finite peer scripts can coexist with the three actual
recursive-peer redexes. The fixed block policy places the store site in
at most one peer footprint. -/
inductive Peers (rel : OpenCall.ScalarRel) (p : Sparse.Place) (v w : Sparse.Scalar) (footprint : Footprint) :
    Thread → Thread → Prop where
  | finite {t s} : PeerRelated rel footprint t s → Peers rel p v w footprint t s
  | call : p ∈ footprint → Peers rel p v w footprint (.inl call) (.inl call)
  | write : p ∈ footprint → Peers rel p v w footprint (.inl (body p v)) (.inl (body p w))
  | discard : p ∈ footprint → Peers rel p v w footprint (.inl discard) (.inl discard)

@[expose] def CallerCodeAt (depth : Bool) (pool : Pool) : Prop :=
  ∀ {e : Source.Expr}, pool.threads[0]? = some (.inl e) → FiniteCodeAt depth e

abbrev CallerCode := CallerCodeAt false

abbrev Related (m : Model) (pF pG spin : Sparse.Place) (v w : Sparse.Scalar) :=
  RelatedUsing m (Peers m.scalarRel spin v w) (Phase m pF pG) CallerCode

/-- Slot zero has returned and the only running slot is the recursive peer. -/
@[expose] def parked (state : Sparse.State) : Pool :=
  pool (.inr (.val []), state) [.inl call]

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop
