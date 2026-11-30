module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Open
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.State
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Access
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped.Protected
open Entry (retagRoot)
open Entry.Interleaved.FinitePools (Footprint Permits PeerMachine PeerEffect)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (Separate StablePermit)
open OpenCall (overwrite)

theorem peer_retag {loc : Location} {old : Sparse.NumericTag} {child : CallId} {root : Sparse.Item}
    {p : Sparse.Place} {s : Sparse.State} (other : p.location.1 ≠ loc.1)
    (permit : StablePermit p s) :
    StablePermit p (retagRoot s loc old child root) := by
  exact PhaseScheduler.Peer.Reciprocal.preserve (before := s)
    ⟨rfl, by simp [retagRoot, replaceBlock, other]⟩ permit

theorem overwrite_live {m : Model} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State}
    {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    (held : Live m loc old via child root t s) (sep : Separate m p) (outside : p.location.1 ≠ loc.1)
    (values : m.scalarRel v w) (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS) :
    Live m loc old via child root (overwrite t p.location v) (overwrite s p.location w) := by
  let childModel : Model := { m with owners := ChildOwners m loc old via child }
  have other : p.location ≠ loc := fun eq => outside (congrArg Prod.fst eq)
  have site : Separate childModel p := ⟨sep.pointerBlock, sep.protectedBlock, fun privateAt =>
    (private_or_site privateAt).elim sep.publicByte other⟩
  refine { held with world := PhaseScheduler.Peer.overwrite_world (m := childModel) site values atT atS held.world
                     targetWF := OpenCall.overwrite_wf held.targetWF atT
                     targetFootprint := ⟨held.targetFootprint.protectedEntry, held.targetFootprint.footprint⟩
                     sourceFootprint := ⟨held.sourceFootprint.protectedEntry, held.sourceFootprint.footprint⟩
                     publicByte := ?_ }
  simpa [PublicAt, overwrite, other.symm] using held.publicByte

private theorem preserve_effect {m : Model} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {footprint : Footprint} {t s t' s' : Sparse.State}
    (held : Live m loc old via child root t s)
    (permitsT : Permits footprint t) (permitsS : Permits footprint s)
    (policy : ∀ p ∈ footprint, Separate m p ∧ p.location.1 ≠ loc.1)
    (effect : PeerEffect m.scalarRel footprint t s t' s') :
    Live m loc old via child root t' s' := by
  cases effect with
  | idle => exact held
  | @store v w p member values =>
    obtain ⟨_, atT⟩ := (permitsT p member).allocated
    obtain ⟨_, atS⟩ := (permitsS p member).allocated
    exact overwrite_live held (policy p member).1 (policy p member).2 values atT atS

theorem match_peer {m : Model} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {footprint : Footprint} {t s t' : Sparse.State}
    {peerRel : Footprint → Thread → Thread → Prop} {e : Source.Expr} {source next : Thread}
    (machine : PeerMachine m peerRel) (held : Live m loc old via child root t s)
    (related : peerRel footprint (.inl e) source) (permitT : Permits footprint t) (permitS : Permits footprint s)
    (policy : ∀ p ∈ footprint, Separate m p ∧ p.location.1 ≠ loc.1)
    (actual : Entry.Scheduled.Step m.targetProgram t e next t') :
    ∃ nextS s', Concurrent.LocalSteps (Entry.Scheduled.Step m.sourceProgram) 1 source s nextS s' ∧
      peerRel footprint next nextS ∧ Live m loc old via child root t' s' ∧
      Permits footprint t' ∧ Permits footprint s' := by
  obtain ⟨nextS, s', run, after, effect⟩ := machine.step related permitT permitS actual
  exact ⟨nextS, s', run, after, preserve_effect held permitT permitS policy effect,
    Entry.Interleaved.FinitePools.effect_own effect permitT permitS⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected
