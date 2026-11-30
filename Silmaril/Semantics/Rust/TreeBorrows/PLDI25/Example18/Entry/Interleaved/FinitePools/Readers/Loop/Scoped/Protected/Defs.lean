module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected

open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Separate)
open OpenCall (Program callExpr seq)
open Callee.Read.Scoped (inside closed)
open Callee.Read.Scoped.Protected (redex Site Live ChildOwners bytePlace)

/-- The child receives the actual call ID as its argument. -/
@[expose] def callAndClose (id : Source.Expr) : Source.Expr :=
  .letE (some "nested") (.call (.val [.function "h"]) id) (seq (.endCall id) (.var "nested"))

@[expose] def entry : Source.Expr :=
  .letE (some "childCall") .initCall (callAndClose (.var "childCall"))

structure Reborrow where
  location : Location
  old : Sparse.NumericTag
  root : Sparse.Item

/-- The child site in the incoming heap, before the parent allocation and retag. -/
structure IncomingSite (borrow : Reborrow) (view : HeapletView) (owners : CallMap)
    (referent : Location) (allowed : Sparse.Place → Prop) (t s : Sparse.State) : Prop where
  outside : borrow.location.1 ≠ referent.1
  publicByte : ¬ view.privateAt owners borrow.location
  allocated : (s.heap borrow.location).isSome = true
  target : t.blocks borrow.location.1 = some [borrow.root]
  source : s.blocks borrow.location.1 = some [borrow.root]
  tag : borrow.root.info.tag = borrow.old
  storesApart : ∀ p, allowed p → p.location.1 ≠ borrow.location.1

/-- Disjointness is checked against each actual fixed peer footprint. -/
abbrev PeerSites (borrow : Reborrow) (footprints : List Footprint) :=
  ∀ {j : Nat} {footprint : Footprint} {p : Sparse.Place},
    footprints[j]? = some footprint → p ∈ footprint → p.location.1 ≠ borrow.location.1

abbrev EntryBodies (programT programS : Program) (argsT argsS : Source.Result) :=
  ∃ fnT fnS, programT "f" = some fnT ∧ programS "f" = some fnS ∧
    fnT.apply argsT = entry ∧ fnS.apply argsS = entry

/-- The certified child either returns its reborrow or reads through it before closing. -/
inductive ChildMode where
  | pointer
  | read

@[expose] def readPointer (ptr : Source.Expr) : Source.Expr := .copy (.deref ptr 1)

@[expose] def ChildMode.body (mode : ChildMode) (site : Reborrow) (id : Source.Expr) : Source.Expr :=
  let retag := .retag (.val [.pointer site.location site.old]) id .mutable false 1 .fnEntry
  match mode with
  | .pointer => retag
  | .read => .letE (some "protected") retag (readPointer (.var "protected"))

abbrev ChildBodies (programT programS : Program) (site : Reborrow) :=
  ∃ fnT fnS, ∃ mode : ChildMode, programT "h" = some fnT ∧ programS "h" = some fnS ∧
    ∀ child, fnT.apply (.val [.callId child]) = mode.body site (.val [.callId child]) ∧
      fnS.apply (.val [.callId child]) = mode.body site (.val [.callId child])

structure Programs (m : Model) (borrow : Reborrow) (reads : Sparse.Place → Prop) : Prop where
  f : EntryBodies m.targetProgram m.sourceProgram m.argFT m.argFS
  h : ChildBodies m.targetProgram m.sourceProgram borrow
  g : GCertificate m.targetProgram m.sourceProgram m.argGT m.argGS reads m.allowed m.scalarRel
  readSite : ∀ p, reads p → p.location.1 ≠ borrow.location.1
  storeSite : ∀ p, m.allowed p → Separate m p
  zero : m.scalarRel (.integer 0) (.integer 0)

abbrev Ready (m : Model) (reads : Sparse.Place → Prop) := Reserved m reads reads

structure Before (m : Model) (borrow : Reborrow) (reads : Sparse.Place → Prop) (t s : Sparse.State) : Prop where
  parent : Ready m reads t s
  site : Site m borrow.location borrow.old borrow.root t s
  bounds : Entry.OwnersBelow m.owners s.nextTag

structure EmptyFrame (m : Model) (borrow : Reborrow) (reads : Sparse.Place → Prop)
    (child : CallId) (t s : Sparse.State) : Prop where
  frame : OpenFrame m reads reads child t s
  targetWF : Source.StateWF t
  site : Site m borrow.location borrow.old borrow.root t s
  bounds : Entry.OwnersBelow m.owners s.nextTag

/-- The actual live child and the parent frame at its exact projected
close state share the current heaps. The read sites use the live owner map. -/
structure LiveFrame (m : Model) (borrow : Reborrow) (reads : Sparse.Place → Prop)
    (child : CallId) (via : Sparse.NumericTag) (t s : Sparse.State) : Prop where
  world : Live m borrow.location borrow.old via child borrow.root t s
  reads : ReadSites reads m.view (ChildOwners m borrow.location borrow.old via child) m.loc t s
  parent : PhaseScheduler.Aliases.Reserved m (closed t child) (closed s child)

inductive BeforeRetag (borrow : Reborrow) (child : CallId) : Source.Expr → Prop where
  | bindId : BeforeRetag borrow child (.letE (some "childCall") (.val [.callId child]) (callAndClose (.var "childCall")))
  | dispatch : BeforeRetag borrow child (inside child (callExpr "h" (.val [.callId child])))
  | retagging (mode : ChildMode) :
      BeforeRetag borrow child (inside child (mode.body borrow (.val [.callId child])))

/-- Pointer results are matched literally. Values loaded from the byte
are matched by the model's scalar relation. -/
inductive ChildResult (m : Model) (borrow : Reborrow) : Sparse.Scalar → Sparse.Scalar → Prop where
  | pointer (via : Sparse.NumericTag) : ChildResult m borrow (.pointer borrow.location via) (.pointer borrow.location via)
  | read {v w} : m.scalarRel v w → ChildResult m borrow v w

inductive AfterRetag (m : Model) (borrow : Reborrow) (child : CallId) (via : Sparse.NumericTag) :
    Source.Expr → Source.Expr → Prop where
  | bindPointer :
      AfterRetag m borrow child via
        (inside child (.letE (some "protected") (.val [.pointer borrow.location via]) (readPointer (.var "protected"))))
        (inside child (.letE (some "protected") (.val [.pointer borrow.location via]) (readPointer (.var "protected"))))
  | deref :
      AfterRetag m borrow child via
        (inside child (readPointer (.val [.pointer borrow.location via])))
        (inside child (readPointer (.val [.pointer borrow.location via])))
  | copy :
      AfterRetag m borrow child via
        (inside child (.copy (.place (bytePlace borrow.location via))))
        (inside child (.copy (.place (bytePlace borrow.location via))))
  | bindingResult {v w} : ChildResult m borrow v w →
      AfterRetag m borrow child via (inside child (.val [v])) (inside child (.val [w]))
  | closing {v w} : ChildResult m borrow v w →
      AfterRetag m borrow child via (Callee.Read.Scoped.exit child v) (Callee.Read.Scoped.exit child w)

inductive Local (m : Model) (borrow : Reborrow) (reads : Sparse.Place → Prop) : Slot → Slot → Prop where
  | dispatch {t s} : Before m borrow reads t s → Local m borrow reads (PhaseScheduler.entryT m t) (PhaseScheduler.entryS m s)
  | opening {t s} : Before m borrow reads t s → Local m borrow reads (.inl (seq entry m.restFT), t) (.inl (seq entry m.restFS), s)
  | empty {child t s e} : BeforeRetag borrow child e → EmptyFrame m borrow reads child t s →
      Local m borrow reads (.inl (seq e m.restFT), t) (.inl (seq e m.restFS), s)
  | live {child via t s eT eS} : AfterRetag m borrow child via eT eS → LiveFrame m borrow reads child via t s →
      Local m borrow reads (.inl (seq eT m.restFT), t) (.inl (seq eS m.restFS), s)
  | resuming {t s v w} : ChildResult m borrow v w → Ready m reads t s →
      Local m borrow reads (.inl (seq (seq (.val [.poison]) (.val [v])) m.restFT), t)
        (.inl (seq (seq (.val [.poison]) (.val [w])) m.restFS), s)
  | resultValue {t s v w} : ChildResult m borrow v w → Ready m reads t s →
      Local m borrow reads (.inl (seq (.val [v]) m.restFT), t)
        (.inl (seq (.val [w]) m.restFS), s)

theorem BeforeRetag.retag {borrow : Reborrow} {child : CallId} :
    BeforeRetag borrow child (inside child (redex borrow.location borrow.old child)) :=
  .retagging .pointer

theorem AfterRetag.bindResult {m : Model} {borrow : Reborrow} {child : CallId} {via : Sparse.NumericTag} :
    AfterRetag m borrow child via (inside child (.val [.pointer borrow.location via]))
      (inside child (.val [.pointer borrow.location via])) :=
  .bindingResult (.pointer via)

/-- The pointer-returning child reaches the original close phase. -/
theorem AfterRetag.close {m : Model} {borrow : Reborrow} {child : CallId} {via : Sparse.NumericTag} :
    AfterRetag m borrow child via (Callee.Read.Scoped.exit child (.pointer borrow.location via))
      (Callee.Read.Scoped.exit child (.pointer borrow.location via)) :=
  .closing (.pointer via)

/-- The pointer-returning child resumes the original parent continuation. -/
theorem Local.resume {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Sparse.State} {via : Sparse.NumericTag} (held : Ready m reads t s) :
    Local m borrow reads (.inl (seq (seq (.val [.poison]) (.val [.pointer borrow.location via])) m.restFT), t)
      (.inl (seq (seq (.val [.poison]) (.val [.pointer borrow.location via])) m.restFS), s) :=
  .resuming (.pointer via) held

theorem Local.result {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Sparse.State} {via : Sparse.NumericTag} (held : Ready m reads t s) :
    Local m borrow reads (.inl (seq (.val [.pointer borrow.location via]) m.restFT), t)
      (.inl (seq (.val [.pointer borrow.location via]) m.restFS), s) :=
  .resultValue (.pointer via) held

abbrev Phase (m : Model) (borrow : Reborrow) (reads : Sparse.Place → Prop) (t s : Slot) :=
  Local m borrow reads t s ∨ Tail m reads reads t s

abbrev Related (m : Model) (borrow : Reborrow) (reads : Sparse.Place → Prop) (spin : Sparse.Place)
    (v w : Sparse.Scalar) :=
  RelatedUsing m (Peers m.scalarRel spin v w) (Phase m borrow reads) (fun _ => True)

abbrev Advance (m : Model) (borrow : Reborrow) (reads : Sparse.Place → Prop)
    (t s : Sparse.State) (eT eS : Source.Expr) :=
  ∃ nextT nextS t' s',
    Scheduled.Step m.targetProgram t eT nextT t' ∧
    (∀ {next after}, Scheduled.Step m.targetProgram t eT next after → next = nextT ∧ after = t') ∧
    Scheduled.Step m.sourceProgram s eS nextS s' ∧
    Phase m borrow reads (nextT, t') (nextS, s') ∧
    ∀ p, p.location.1 ≠ borrow.location.1 → PhaseScheduler.Peer.Keeps p t t' ∧ PhaseScheduler.Peer.Keeps p s s'

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
