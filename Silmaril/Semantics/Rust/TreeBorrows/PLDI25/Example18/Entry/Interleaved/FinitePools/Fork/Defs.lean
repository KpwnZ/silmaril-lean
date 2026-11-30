module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork

open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (physicalRank)
open OpenCall (seq)

/-- The frozen fork head returns poison without evaluating its operand or
changing shared state. The operand becomes the one spawned expression. -/
inductive Head (program : OpenCall.Program) : Source.HeadRelation where
  | scheduled {e s e' s' spawned} : Scheduled.Head program e s e' s' spawned →
      Head program e s e' s' spawned
  | fork {body s} : Head program (.fork body) s (.val [.poison]) s [body]

/-- Use the existing replacement, then append children in primitive spawn order. -/
@[expose] def replaceAndAppend (p : Pool) (i : Nat) (next : Thread) (state : Sparse.State)
    (spawned : List Source.Expr) : Pool :=
  ⟨(p.replace i next state).threads ++ spawned.map asThread, state⟩

/-- The selected primitive takes place on the physical pool. The event records
the exact spawn list, including the empty list for the existing no-fork steps. -/
inductive Step (program : OpenCall.Program) : Pool → Nat → List Source.Expr → Pool → Prop where
  | run {p i e e' state spawned} :
      p.threads[i]? = some (.inl e) → Source.PrimStep (Head program) e p.state e' state spawned →
      Step program p i spawned (replaceAndAppend p i (asThread e') state spawned)

@[expose] def splitFootprints (footprints : List Footprint) (j : Nat)
    (parent child : Footprint) : List Footprint :=
  footprints.set j parent ++ [child]

/-- Split the footprint of peer index `j` (physical index `j + 1`).
Permit ownership is inherited from the whole footprint. -/
structure Split (footprints : List Footprint) (j : Nat) (parent child : Footprint) : Prop where
  original : footprints[j]? = some (parent ++ child)
  separate : ∀ {p q : Sparse.Place}, p ∈ parent → q ∈ child → p.location.1 ≠ q.location.1

/-- The physical pools contain one distinguished pending fork. All other
peers have the usual frames, and the main slot has the usual alias-aware
relation at its current phase. The two scripts use their own parts of the
pre-fork footprint. -/
structure Pending (m : Model) (footprints : List Footprint) (j : Nat) (parent child : Footprint)
    (parentT parentS childT childS : Source.Expr) (t s : Pool) : Prop where
  targetLength : t.threads.length = footprints.length + 1
  sourceLength : s.threads.length = footprints.length + 1
  forkT : t.threads[j + 1]? = some (.inl (seq (.fork childT) parentT))
  forkS : s.threads[j + 1]? = some (.inl (seq (.fork childS) parentS))
  parentScript : Script m.scalarRel parent parentT parentS
  childScript : Script m.scalarRel child childT childS
  permitT : Permits (parent ++ child) t.state
  permitS : Permits (parent ++ child) s.state
  others : ∀ {k footprint}, k ≠ j → footprints[k]? = some footprint →
    ∃ a b, t.threads[k + 1]? = some a ∧ s.threads[k + 1]? = some b ∧
      PeerRelated m.scalarRel footprint a b ∧ Permits footprint t.state ∧ Permits footprint s.state
  main : ∃ a b, t.threads[0]? = some a ∧ s.threads[0]? = some b ∧
    ((∃ n, PrefixPairFor m (PhaseScheduler.Aliases.Phase m) (n + 1) (a, t.state) (b, s.state)) ∨
      PhaseScheduler.Aliases.Phase m (a, t.state) (b, s.state) ∧
        ∀ {e}, b = .inl e → Scheduled.SourceContinuation m e)

@[expose] def activeAt (p : Pool) (i : Nat) : Prop :=
  ∃ e, p.threads[i]? = some (.inl e)

/-- Local consequences of the matched fork, including the live-slot and rank
facts at birth. The selected source index takes one real step. -/
structure Matched (program : OpenCall.Program) (i : Nat) (childT childS : Source.Expr)
    (t s t' s' : Pool) : Prop where
  sourceStep : Step program s i [childS] s'
  states : t'.state = t.state ∧ s'.state = s.state
  lengths : t'.threads.length = t.threads.length + 1 ∧ s'.threads.length = s.threads.length + 1
  childSlots : t'.threads[t.threads.length]? = some (asThread childT) ∧
    s'.threads[t.threads.length]? = some (asThread childS)
  oldLookups : ∀ k, k < t.threads.length → k ≠ i →
    t'.threads[k]? = t.threads[k]? ∧ s'.threads[k]? = s.threads[k]?
  oldActive : ∀ k, k < t.threads.length →
    (activeAt t' k ↔ activeAt t k) ∧ (activeAt s' k ↔ activeAt s k)
  childActive : activeAt t' t.threads.length ↔ activeAt s' t.threads.length
  oldRank : ∀ k, k < t.threads.length → physicalRank t' k = physicalRank t k
  childRank : physicalRank t' t.threads.length = Callee.rank (asThread childT)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork
