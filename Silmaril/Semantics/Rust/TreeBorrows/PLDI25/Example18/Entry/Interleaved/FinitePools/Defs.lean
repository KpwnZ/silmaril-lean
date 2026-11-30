module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Simulation.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools

open PhaseScheduler (Model Phase Slot entryT entryS)
open PhaseScheduler.Peer (StablePermit)
open OpenCall (seq)

/-- One-byte places a peer may write. Block separation is checked between
footprints. A peer may revisit its own places. -/
abbrev Footprint := List Sparse.Place

@[expose] def Permits (footprint : Footprint) (state : Sparse.State) : Prop :=
  ∀ p ∈ footprint, StablePermit p state

/-- Slot zero runs the caller. List index `j` describes physical slot `j + 1`. -/
structure Policy (m : Model) (footprints : List Footprint) : Prop where
  permit : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
    ∀ {p : Sparse.Place}, p ∈ footprint → PhaseScheduler.Peer.Policy m p
  disjoint : ∀ {i j : Nat} {left right : Footprint},
    footprints[i]? = some left → footprints[j]? = some right → i ≠ j →
    ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1

/-- The two unstarted tails have the same store locations, each checked
against the selected slot's finite footprint. -/
inductive Script (r : OpenCall.ScalarRel) (footprint : Footprint) : Source.Expr → Source.Expr → Prop where
  | done : Script r footprint (.val []) (.val [])
  | write {p : Sparse.Place} {v w : Sparse.Scalar} {t s : Source.Expr} :
      p ∈ footprint → r v w → Script r footprint t s →
      Script r footprint (seq (Callee.store p v) t) (seq (Callee.store p w) s)

inductive PeerRelated (r : OpenCall.ScalarRel) (footprint : Footprint) : Thread → Thread → Prop where
  | done : PeerRelated r footprint (.inr (.val [])) (.inr (.val []))
  | write {p : Sparse.Place} {v w : Sparse.Scalar} {t s : Source.Expr} :
      p ∈ footprint → r v w → Script r footprint t s →
      PeerRelated r footprint (.inl (seq (Callee.store p v) t)) (.inl (seq (Callee.store p w) s))
  | bind {t s : Source.Expr} : Script r footprint t s →
      PeerRelated r footprint (.inl (seq (.val [.poison]) t)) (.inl (seq (.val [.poison]) s))

@[expose] def pool (main : Slot) (peers : List Thread) : Pool :=
  ⟨main.1 :: peers, main.2⟩

/-- A peer frame tracks the actual thread at its index and its current
write permits for all places in each of the two shared states. -/
structure FramesFor (peerRel : Footprint → Thread → Thread → Prop) (footprints : List Footprint) (target source : Pool) : Prop where
  targetLength : target.threads.length = footprints.length + 1
  sourceLength : source.threads.length = footprints.length + 1
  atPeer : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
    ∃ t s, target.threads[j + 1]? = some t ∧ source.threads[j + 1]? = some s ∧
      peerRel footprint t s ∧
      Permits footprint target.state ∧ Permits footprint source.state

abbrev Frames (scalarRel : OpenCall.ScalarRel) := FramesFor (PeerRelated scalarRel)

inductive PrefixPairFor (m : Model) (phase : Slot → Slot → Prop) : Nat → Slot → Slot → Prop where
  | pair {n t s atFT atFS} :
      Prefix m.targetProgram m.loc.1 m.cell.location.1 n t (entryT m atFT) →
      Prefix m.sourceProgram m.loc.1 m.cell.location.1 n s (entryS m atFS) →
      phase (entryT m atFT) (entryS m atFS) →
      PrefixPairFor m phase n t s

abbrev PrefixPair (m : Model) := PrefixPairFor m (Phase m)

/-- The caller and each peer are read from the original physical pools. -/
@[expose] def RelatedUsing (m : Model) (peerRel : Footprint → Thread → Thread → Prop) (phase : Slot → Slot → Prop) (grammar : Pool → Prop)
    (footprints : List Footprint) (target source : Pool) : Prop :=
  ∃ t s, target.threads[0]? = some t ∧ source.threads[0]? = some s ∧
    FramesFor peerRel footprints target source ∧
    ((∃ n, PrefixPairFor m phase (n + 1) (t, target.state) (s, source.state)) ∨
      phase (t, target.state) (s, source.state) ∧ grammar source)

@[expose] def RelatedWith (m : Model) (phase : Slot → Slot → Prop) (grammar : Pool → Prop) :=
  RelatedUsing m (PeerRelated m.scalarRel) phase grammar

@[expose] def RelatedFor (m : Model) (phase : Slot → Slot → Prop) :=
  RelatedWith m phase (SourceGrammar m)

@[expose] def Related (m : Model) := RelatedFor m (Phase m)

/-- The two state effects of an actual selected peer reduction. -/
inductive PeerEffect (scalarRel : OpenCall.ScalarRel) (footprint : Footprint) :
    Sparse.State → Sparse.State → Sparse.State → Sparse.State → Prop where
  | idle {t s} : PeerEffect scalarRel footprint t s t s
  | store {t s v w} {p : Sparse.Place} : p ∈ footprint → scalarRel v w →
      PeerEffect scalarRel footprint t s (OpenCall.overwrite t p.location v) (OpenCall.overwrite s p.location w)

/-- The local thread and the concrete heap byte and borrow tree at an
unselected peer are preserved at both physical endpoints. -/
@[expose] def KeepsOthers (footprints : List Footprint) (i : Nat) (t s t' s' : Pool) : Prop :=
  (∀ j, j ≠ i → t'.threads[j]? = t.threads[j]? ∧ s'.threads[j]? = s.threads[j]?) ∧
  ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint → j + 1 ≠ i →
    ∀ {p : Sparse.Place}, p ∈ footprint →
      PhaseScheduler.Peer.Keeps p t.state t'.state ∧ PhaseScheduler.Peer.Keeps p s.state s'.state

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
