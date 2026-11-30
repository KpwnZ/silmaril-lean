module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Open
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.ReadClose
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Close
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Read
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.ChildRead

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected

open PhaseScheduler (Model)
open PhaseScheduler.Peer (Separate StablePermit)
open Entry (retagRoot ownCall)
open Entry.Scheduled.Read (PublicRead)
open Callee.Read.Scoped (closed)
open Entry.Interleaved.FinitePools (Footprint Permits PeerMachine)
open OpenCall (overwrite)

/-- Open the child in the physical runtime. Freshness and the empty pre-retag
world follow from the actual parent state. -/
theorem open_child {m : Model} {loc : Location} {old : Sparse.NumericTag} {root : Sparse.Item}
    {t s : Sparse.State} (world : Parent m t s) (wfT : Source.StateWF t) (site : Site m loc old root t s)
    (framesT framesS : List Source.Frame) :
    let child := s.nextCall
    let t' := Entry.initCall t
    let s' := Entry.initCall s
    Entry.Scheduled.Step m.targetProgram t (Source.fill framesT .initCall)
      (asThread (Source.fill framesT (.val [.callId child]))) t' ∧
    (∀ {next after}, Entry.Scheduled.Step m.targetProgram t (Source.fill framesT .initCall) next after →
      next = asThread (Source.fill framesT (.val [.callId child])) ∧ after = t') ∧
    Entry.Scheduled.Step m.sourceProgram s (Source.fill framesS .initCall)
      (asThread (Source.fill framesS (.val [.callId child]))) s' ∧
    Empty m child t' s' ∧ Source.StateWF t' ∧ Site m loc old root t' s' ∧ m.call ≠ child :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.open_child world wfT site framesT framesS

/-- Match the literal mutable function-entry reborrow and derive the strong
Reserved child footprint and the extended whole-state relation. -/
theorem acquire {m : Model} {loc : Location} {old : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State}
    (held : Empty m child t s) (wfT : Source.StateWF t)
    (site : Site m loc old root t s) (bound : Entry.OwnersBelow m.owners s.nextTag)
    (framesT framesS : List Source.Frame) :
    Acquires m loc old child root t s framesT framesS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.acquire held wfT site bound framesT framesS

/-- The singleton Reserved child contributes a read at its initialized byte. -/
theorem root_snapshot {root : Sparse.Item} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} (clear : root.info.protector = none) (off : Int) :
    Tree.protectorEndAccesses ((childTree root loc old via child).map (Sparse.Item.project off)) child =
      if off = loc.2 then [([old, via], .read)] else [] :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.root_snapshot clear off

/-- Run the actual singleton read plan, invert the target close, and restore
the parent owner map and frame. -/
theorem close {m : Model} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s)
    (framesT framesS : List Source.Frame) :
    Closes m loc old via child t s framesT framesS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.close held framesT framesS

/-- A peer permit on a separate allocation survives the physical reborrow. -/
theorem peer_retag {loc : Location} {old : Sparse.NumericTag} {child : CallId} {root : Sparse.Item}
    {p : Sparse.Place} {s : Sparse.State} (other : p.location.1 ≠ loc.1)
    (permit : StablePermit p s) :
    StablePermit p (retagRoot s loc old child root) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.peer_retag other permit

/-- A paired overwrite outside the child and parent allocations preserves
the live child world at the exact new heap states. -/
theorem overwrite_live {m : Model} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State}
    {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    (held : Live m loc old via child root t s) (sep : Separate m p) (outside : p.location.1 ≠ loc.1)
    (values : m.scalarRel v w) (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS) :
    Live m loc old via child root (overwrite t p.location v) (overwrite s p.location w) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.overwrite_live held sep outside values atT atS

/-- Match an actual certified peer step while the child is live. Peer writes
keep the exact Reserved protector footprint and preserve their permits. -/
theorem match_peer {m : Model} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {footprint : Footprint} {t s t' : Sparse.State}
    {peerRel : Footprint → Thread → Thread → Prop} {e : Source.Expr} {source next : Thread}
    (machine : PeerMachine m peerRel) (held : Live m loc old via child root t s)
    (related : peerRel footprint (.inl e) source) (permitT : Permits footprint t) (permitS : Permits footprint s)
    (policy : ∀ p ∈ footprint, Separate m p ∧ p.location.1 ≠ loc.1)
    (actual : Entry.Scheduled.Step m.targetProgram t e next t') :
    ∃ nextS s', Concurrent.LocalSteps (Entry.Scheduled.Step m.sourceProgram) 1 source s nextS s' ∧
      peerRel footprint next nextS ∧ Live m loc old via child root t' s' ∧
      Permits footprint t' ∧ Permits footprint s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.match_peer machine held related permitT permitS policy actual

/-- Opening, the disjoint child retag, a matched peer write, and closing leave the two parent allocations available. -/
theorem parent_memory {m : Model} {loc : Location} {old : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {s : Sparse.State} {p : Sparse.Place} {v : Sparse.Scalar}
    (otherReferent : loc.1 ≠ m.loc.1) (otherCell : loc.1 ≠ m.cell.location.1)
    (peerCell : p.location.1 ≠ m.cell.location.1) :
    ParentMemory m s (closed (OpenCall.overwrite (Entry.retagRoot (Entry.initCall s) loc old child root)
      p.location v) child) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.parent_memory otherReferent otherCell peerCell

/-- Recover the exact parent Reserved phase, including the cleanup cell and cousin allocations. -/
theorem resume_reserved {m : Model} {beforeT beforeS t s : Sparse.State}
    (before : PhaseScheduler.Aliases.Reserved m beforeT beforeS)
    (world : Parent m t s) (wfT : Source.StateWF t)
    (keptT : ParentMemory m beforeT t) (keptS : ParentMemory m beforeS s) :
    PhaseScheduler.Aliases.Reserved m t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.resume_reserved before world wfT keptT keptS

/-- A certified read on another allocation survives the retag and the
singleton child-owner extension. -/
theorem retag_read {m : Model} {loc : Location} {old : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State} {p : Sparse.Place}
    (held : Empty m child t s) (other : p.location.1 ≠ loc.1)
    (before : PublicRead m.view (ownCall m.owners child []) m.loc t s p) :
    PublicRead m.view (ChildOwners m loc old s.nextTag child) m.loc
      (retagRoot t loc old child root) (retagRoot s loc old child root) p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.retag_read held other before

/-- The actual close from `close` uses the singleton implicit read plan.
Read certificates on other blocks survive its state update and owner erasure. -/
theorem close_read {m : Model} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State} {p : Sparse.Place}
    (held : Live m loc old via child root t s) (other : p.location.1 ≠ loc.1)
    (before : PublicRead m.view (ChildOwners m loc old via child) m.loc t s p) :
    PublicRead m.view m.owners m.loc (closed t child) (closed s child) p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.close_read held other before

/-- The child's own initialized Reserved tag admits a fixed read while protected. -/
theorem live_child_read {m : Model} {loc : Location} {old via : Sparse.NumericTag} {child : CallId}
    {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s) :
    ByteRead m loc via t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.live_child_read held

/-- At the exact successor of close, both retained paths admit a fixed read. -/
theorem resumed_read {m : Model} {loc : Location} {old via tag : Sparse.NumericTag} {child : CallId}
    {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s)
    (path : tag = old ∨ tag = via) :
    ByteRead m loc tag (closed t child) (closed s child) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.resumed_read held path

/-- Exactly the two retained numeric tags certify a fixed read after this close. -/
theorem resumed_read_iff {m : Model} {loc : Location} {old via tag : Sparse.NumericTag} {child : CallId}
    {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s) :
    ByteRead m loc tag (closed t child) (closed s child) ↔ tag = old ∨ tag = via :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.resumed_read_iff held

/-- A live foreign read from the root marks the Reserved leaf conflicted. -/
theorem live_root_conflicts (loc : Location) (old via : Sparse.NumericTag) {child : CallId}
    {calls : List CallId} (live : child ∈ calls) :
    (Entry.reservedChild [old] via child loc.2).readAt calls [old] loc.2 =
      some ⟨.initialized, .reserved true⟩ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.live_root_conflicts loc old via live

theorem copy_byte {m : Model} {loc : Location} {tag : Sparse.NumericTag} {t s : Sparse.State}
    (read : ByteRead m loc tag t s) (framesT framesS : List Source.Frame) :
    Copies m loc tag t s framesT framesS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.copy_byte read framesT framesS

/-- The literal close, poison discard, and resumed copy through either retained tag. -/
theorem close_then_copy {m : Model} {loc : Location} {old via tag : Sparse.NumericTag} {child : CallId}
    {root : Sparse.Item} {t s : Sparse.State} (held : Live m loc old via child root t s)
    (path : tag = old ∨ tag = via) : ClosesAndCopies m loc old via tag child t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.close_then_copy held path

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected
