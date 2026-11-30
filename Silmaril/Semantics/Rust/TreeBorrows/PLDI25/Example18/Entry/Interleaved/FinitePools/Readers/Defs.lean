module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers

open PhaseScheduler (Model Slot Active CleanupPhase)
open PhaseScheduler.Aliases (Reserved afterCopy atStore afterStore)
open Scheduled.Read (PublicRead ReaderTables FinitePoolCode)
open OpenCall (callExpr seq)

/-- The values already loaded at a named binding or return are part of the
expression pair. A peer overwrite can change the heap without changing them. -/
inductive ReaderAt (rel : OpenCall.ScalarRel) (name : String) (p : Sparse.Place)
    (argT argS : Source.Result) : Source.Expr → Source.Expr → Prop where
  | dispatch : ReaderAt rel name p argT argS (callExpr name argT) (callExpr name argS)
  | copy : ReaderAt rel name p argT argS (Callee.Read.body p) (Callee.Read.body p)
  | bind {v w : Sparse.Scalar} : rel v w →
      ReaderAt rel name p argT argS (Callee.Read.loaded v) (Callee.Read.loaded w)
  | discard {v w : Sparse.Scalar} : rel v w →
      ReaderAt rel name p argT argS (.val [v]) (.val [w])

structure Programs (m : Model) (pF pG : Sparse.Place) : Prop where
  target : ReaderTables m.targetProgram pF pG
  source : ReaderTables m.sourceProgram pF pG
  otherBlock : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1
  zero : m.scalarRel (.integer 0) (.integer 0)

structure ReservedReaders (m : Model) (pF pG : Sparse.Place) (t s : Sparse.State) : Prop where
  held : Reserved m t s
  f : PublicRead m.view m.owners m.loc t s pF
  g : PublicRead m.view m.owners m.loc t s pG

structure ActiveReader (m : Model) (pG : Sparse.Place) (t s : Sparse.State) : Prop where
  held : Active m t s
  g : PublicRead m.activeView m.owners m.loc t s pG

inductive Phase (m : Model) (pF pG : Sparse.Place) : Slot → Slot → Prop where
  | f {eT eS : Source.Expr} {t s : Sparse.State} :
      ReaderAt m.scalarRel "f" pF m.argFT m.argFS eT eS →
      ReservedReaders m pF pG t s → Phase m pF pG (.inl (seq eT m.restFT), t) (.inl (seq eS m.restFS), s)
  | copy {t s : Sparse.State} :
      ReservedReaders m pF pG t s → Phase m pF pG (.inl m.restFT, t) (.inl m.restFS, s)
  | deref {t s : Sparse.State} :
      ReservedReaders m pF pG t s → Phase m pF pG (.inl (afterCopy m true), t) (.inl (afterCopy m false), s)
  | write {t s : Sparse.State} :
      ReservedReaders m pF pG t s → Phase m pF pG (.inl (atStore m true), t) (.inl (atStore m false), s)
  | discard {t s : Sparse.State} :
      ActiveReader m pG t s → Phase m pF pG (.inl (afterStore m true), t) (.inl (afterStore m false), s)
  | g {eT eS : Source.Expr} {t s : Sparse.State} :
      ReaderAt m.scalarRel "g" pG m.argGT m.argGS eT eS →
      ActiveReader m pG t s → Phase m pF pG (.inl (seq eT m.restGT), t) (.inl (seq eS m.restGS), s)
  | cleanup {t s : Slot} : CleanupPhase m t s → Phase m pF pG t s

abbrev Related (m : Model) (pF pG : Sparse.Place) :=
  RelatedWith m (Phase m pF pG) FinitePoolCode

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers
