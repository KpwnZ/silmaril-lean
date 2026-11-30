module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Close
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.World
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Facts

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped

open Entry (ownCall initCall)
open Entry.Scheduled.Read (PublicRead)
open OpenCall (Program ScalarRel callExpr overwrite)
open PhaseScheduler.Peer (StablePermit)

/-- Open a fresh explicit child in the actual evaluation contexts, deriving the empty footprint on both sides. -/
theorem open_focus {programT programS : Program} {writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {parent : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State}
    (world : Callee.World writes rel view owners parent tag cell loc phase t s)
    (wfT : Source.StateWF t) (bound : Entry.OwnersBelow owners s.nextTag) (framesT framesS : List Source.Frame) :
    Entry.Scheduled.Step programT t (Source.fill framesT .initCall)
      (asThread (Source.fill framesT (.val [.callId s.nextCall]))) (initCall t) ∧
    (∀ {next after}, Entry.Scheduled.Step programT t (Source.fill framesT .initCall) next after →
      next = asThread (Source.fill framesT (.val [.callId s.nextCall])) ∧ after = initCall t) ∧
    Entry.Scheduled.Step programS s (Source.fill framesS .initCall)
      (asThread (Source.fill framesS (.val [.callId s.nextCall]))) (initCall s) ∧
    OpenWorld writes rel view owners parent s.nextCall tag cell loc phase (initCall t) (initCall s) ∧
    parent ≠ s.nextCall :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.open_focus world wfT bound framesT framesS

/-- The physical opening and let binding reach the child dispatch with the parent
world and public read sites available under the new empty owner entry. -/
theorem open_and_bind {programT programS : Program} {reads writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {parent : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State} {v w : Sparse.Scalar}
    (world : Callee.World writes rel view owners parent tag cell loc phase t s)
    (wfT : Source.StateWF t) (bound : Entry.OwnersBelow owners s.nextTag)
    (sites : ∀ p, reads p → PublicRead view owners loc t s p)
    (framesT framesS : List Source.Frame) :
    let child := s.nextCall
    Concurrent.LocalSteps (Entry.Scheduled.Step programT) 2 (.inl (Source.fill framesT (entry (.val [v])))) t
      (asThread (Source.fill framesT (inside child (callExpr "h" (.val [v]))))) (initCall t) ∧
    Concurrent.LocalSteps (Entry.Scheduled.Step programS) 2 (.inl (Source.fill framesS (entry (.val [w])))) s
      (asThread (Source.fill framesS (inside child (callExpr "h" (.val [w]))))) (initCall s) ∧
    OpenWorld writes rel view owners parent child tag cell loc phase (initCall t) (initCall s) ∧
    (∀ p, reads p → PublicRead view (ownCall owners child []) loc (initCall t) (initCall s) p) ∧ parent ≠ child :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.open_and_bind world wfT bound sites framesT framesS

/-- The literal nested-result let substitutes the returned scalar before EndCall. -/
theorem bind_child_return {programT programS : Program} {rel : ScalarRel} {child : CallId}
    {t s : Sparse.State} {v w : Sparse.Scalar} (values : rel v w)
    (framesT framesS : List Source.Frame) :
    Entry.Scheduled.Step programT t (Source.fill framesT (inside child (.val [v])))
      (asThread (Source.fill framesT (exit child v))) t ∧
    (∀ {next after}, Entry.Scheduled.Step programT t (Source.fill framesT (inside child (.val [v]))) next after →
      next = asThread (Source.fill framesT (exit child v)) ∧ after = t) ∧
    Entry.Scheduled.Step programS s (Source.fill framesS (inside child (.val [w])))
      (asThread (Source.fill framesS (exit child w))) s ∧ rel v w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.bind_child_return values framesT framesS

/-- Match the child lookup and actual argument substitution under the explicit scope. -/
theorem dispatch {programT programS : Program} {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {child : CallId} {v w : Sparse.Scalar} {t s : Sparse.State}
    (table : ChildCertificate programT programS reads writes rel) (args : rel v w)
    (framesT framesS : List Source.Frame) :
    ∃ bodyT bodyS,
      Entry.Scheduled.Step programT t (Source.fill framesT (inside child (callExpr "h" (.val [v]))))
        (asThread (Source.fill framesT (inside child bodyT))) t ∧
      (∀ {next after}, Entry.Scheduled.Step programT t (Source.fill framesT (inside child (callExpr "h" (.val [v])))) next after →
        next = asThread (Source.fill framesT (inside child bodyT)) ∧ after = t) ∧
      Entry.Scheduled.Step programS s (Source.fill framesS (inside child (callExpr "h" (.val [w]))))
        (asThread (Source.fill framesS (inside child bodyS))) s ∧ BodyUsing reads writes rel bodyT bodyS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.dispatch table args framesT framesS

/-- Invert any actual target child-body step and match it on the source, preserving the parent world and empty child footprint. -/
theorem body_step {programT programS : Program} {reads writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {parent child : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State} {eT eS : Source.Expr}
    (held : OpenWorld writes rel view owners parent child tag cell loc phase t s)
    (sites : ∀ p, reads p → PublicRead view (ownCall owners child []) loc t s p)
    (related : BodyUsing reads writes rel eT eS) (running : eT.toResult = none)
    (framesT framesS : List Source.Frame) :
    ∃ outT outS t' s',
      Entry.Scheduled.Step programT t (Source.fill framesT (inside child eT))
        (asThread (Source.fill framesT (inside child outT))) t' ∧
      (∀ {next after}, Entry.Scheduled.Step programT t (Source.fill framesT (inside child eT)) next after →
        next = asThread (Source.fill framesT (inside child outT)) ∧ after = t') ∧
      Entry.Scheduled.Step programS s (Source.fill framesS (inside child eS))
        (asThread (Source.fill framesS (inside child outS))) s' ∧
      BodyUsing reads writes rel outT outS ∧ OpenWorld writes rel view owners parent child tag cell loc phase t' s' ∧
      (∀ p, reads p → PublicRead view (ownCall owners child []) loc t' s' p) ∧ AccessEffect writes rel t s t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.body_step held sites related running framesT framesS

/-- Run and invert the existing EndCall head. The empty child contributes no implicit accesses, and its owner and live entry are removed. -/
theorem explicit_child_close {programT programS : Program} {writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {parent child : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State}
    (world : OpenWorld writes rel view owners parent child tag cell loc phase t s)
    (framesT framesS : List Source.Frame) :
    Entry.Scheduled.Step programT t (Source.fill framesT (.endCall (.val [.callId child])))
      (asThread (Source.fill framesT (.val [.poison]))) (closed t child) ∧
    (∀ {next after}, Entry.Scheduled.Step programT t (Source.fill framesT (.endCall (.val [.callId child]))) next after →
      next = asThread (Source.fill framesT (.val [.poison])) ∧ after = closed t child) ∧
    Entry.Scheduled.Step programS s (Source.fill framesS (.endCall (.val [.callId child])))
      (asThread (Source.fill framesS (.val [.poison]))) (closed s child) ∧
    Callee.World writes rel view owners parent tag cell loc phase (closed t child) (closed s child) ∧
    (ownCall owners child []).erase child = owners ∧
    child ∉ (closed t child).calls ∧ child ∉ (closed s child).calls :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.explicit_child_close world framesT framesS

/-- Close the child and perform the real let reduction that resumes with its related return values. -/
theorem close_and_resume {programT programS : Program} {reads writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {parent child : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State} {v w : Sparse.Scalar}
    (held : OpenWorld writes rel view owners parent child tag cell loc phase t s)
    (sites : ∀ p, reads p → PublicRead view (ownCall owners child []) loc t s p)
    (values : rel v w) (framesT framesS : List Source.Frame) :
    Concurrent.LocalSteps (Entry.Scheduled.Step programT) 2
      (asThread (Source.fill framesT (exit child v))) t
      (asThread (Source.fill framesT (.val [v]))) (closed t child) ∧
    Concurrent.LocalSteps (Entry.Scheduled.Step programS) 2
      (asThread (Source.fill framesS (exit child w))) s
      (asThread (Source.fill framesS (.val [w]))) (closed s child) ∧
    Callee.World writes rel view owners parent tag cell loc phase (closed t child) (closed s child) ∧
    (∀ p, reads p → PublicRead view owners loc (closed t child) (closed s child) p) ∧
    (ownCall owners child []).erase child = owners ∧ rel v w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.close_and_resume held sites values framesT framesS

/-- A matched fixed-tree public write, including a certified peer write,
preserves the open child world and public read certificates. -/
theorem public_write_preserves {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {parent child : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State}
    {p : Sparse.Place} {v w : Sparse.Scalar}
    (held : OpenWorld writes rel view owners parent child tag cell loc phase t s)
    (sites : ∀ p, reads p → PublicRead view (ownCall owners child []) loc t s p)
    (allowed : writes p) (values : rel v w) :
    OpenWorld writes rel view owners parent child tag cell loc phase
      (overwrite t p.location v) (overwrite s p.location w) ∧
    (∀ q, reads q → PublicRead view (ownCall owners child []) loc
      (overwrite t p.location v) (overwrite s p.location w) q) :=
  ⟨Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.overwrite_world held (held.world.writes p allowed) values,
    Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.effect_reads sites held.world.writes (.store allowed values)⟩

/-- A stable peer permit survives opening a child on the shared state. -/
theorem peer_opened {s : Sparse.State} {p : Sparse.Place} (permit : StablePermit p s) :
    StablePermit p (Entry.initCall s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.peer_opened permit

/-- A stable peer permit survives closing the empty child on the shared state. -/
theorem peer_closed {s : Sparse.State} {child : CallId} {p : Sparse.Place} (permit : StablePermit p s) :
    StablePermit p (closed s child) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.peer_closed permit

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped
