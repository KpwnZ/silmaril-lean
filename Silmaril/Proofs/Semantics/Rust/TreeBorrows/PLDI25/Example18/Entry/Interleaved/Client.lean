module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Access
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Pool

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
open PhaseScheduler (Phase Slot entryT entryS)
open PhaseScheduler.Peer (Policy StablePermit StablePools pool)
open OpenCall (seq overwrite)

theorem entry_public {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {block : Block} {argFT argFS argGT argGS : Source.Result} {l : Location}
    (otherCell : l.1 ≠ block) (otherRef : l.1 ≠ loc.1) (publicByte : ¬ view.privateAt owners l) :
    let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
      argFT argFS argGT argGS
    ¬ m.view.privateAt m.owners l := by
  dsimp only
  rintro (localAt | ⟨c, tag, payload, active, lookup, member⟩)
  · rcases localAt with allowed | before
    · exact otherCell (congrArg Prod.fst allowed)
    · exact publicByte (.inl before)
  · by_cases isNew : c = s.nextCall
    · subst c
      have payloadEq : [([old, s.nextTag + 1], loc)] = payload := by
        simpa [Scheduled.model, Entry.ownCall] using lookup
      cases payloadEq
      exact otherRef (congrArg (fun pair : Tag × Location => pair.2.1) (List.mem_singleton.mp member))
    · have oldLookup : owners c = some payload := by
        simpa [Scheduled.model, Entry.ownCall, isNew] using lookup
      exact publicByte (.inr ⟨c, tag, payload, active, oldLookup, member⟩)

/-- Freshness also keeps the peer outside the new local heaplet.
Only the new token and local cell can add private facts. -/
theorem entry_policy {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {block : Block} {argFT argFS argGT argGS : Source.Result} {p : Sparse.Place}
    (fresh : Allocation.FreshBlock s.heap block) (permit : StablePermit p s)
    (otherRef : p.location.1 ≠ loc.1) (publicByte : ¬ view.privateAt owners p.location)
    (calleeAway : ∀ q, allowed q → p.location.1 ≠ q.location.1) :
    Policy (Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
      argFT argFS argGT argGS) p := by
  obtain ⟨v, byte⟩ := permit.allocated
  have otherCell := Nat.ne_of_lt (fresh.above p.location (by simp [byte]))
  exact ⟨⟨otherCell, otherRef, entry_public otherCell otherRef publicByte⟩, calleeAway⟩

theorem literal_interleaving {programT programS : OpenCall.Program} {allowed : Sparse.Place → Prop}
    {scalarRel : OpenCall.ScalarRel} {resultRel : OpenCall.ResultRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {argFT argFS argGT argGS : Source.Result} {peer : Sparse.Place}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bound : OwnersBelow owners s.nextTag)
    (tables : Callee.ProgramRel programT programS allowed scalarRel resultRel)
    (argsF : resultRel argFT argFS) (argsG : resultRel argGT argGS)
    (writes : ∀ p, allowed p → Callee.PublicStore view owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (permitT : StablePermit peer t) (permitS : StablePermit peer s)
    (otherRef : peer.location.1 ≠ loc.1) (publicPeer : ¬ view.privateAt owners peer.location)
    (calleeAway : ∀ q, allowed q → peer.location.1 ≠ q.location.1)
    (beforeT : t.heap peer.location = some (.integer 1))
    (beforeS : s.heap peer.location = some (.integer 1))
    (written : scalarRel (.integer 2) (.integer 2)) :
    ∃ block atFT atFS,
      let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
        argFT argFS argGT argGS
      let initialPeer : Thread := .inl (seq (Callee.store peer (.integer 2)) (.val []))
      let nextPeer : Thread := .inl (seq (.val [.poison]) (.val []))
      let target := pool (Scheduled.initial t loc old argFT argGT true) initialPeer
      let source := pool (Scheduled.initial s loc old argFS argGS false) initialPeer
      let targetAfter := pool (entryT m atFT) nextPeer
      let sourceAfter := pool (entryS m atFS) nextPeer
      let schedule := [0, 1] ++ List.replicate 11 0
      Policy m peer ∧ PhaseScheduler.RelatedPrograms m ∧
      Concurrent.PoolSteps (Scheduled.Step programT) target schedule targetAfter ∧
      Concurrent.PoolSteps (Scheduled.Step programS) source schedule sourceAfter ∧
      targetAfter.state.heap peer.location = some (.integer 2) ∧
      sourceAfter.state.heap peer.location = some (.integer 2) ∧
      StablePools m peer targetAfter sourceAfter := by
  obtain ⟨block, baseT, baseS, fresh, entryT', entryS', reserved⟩ :=
    Init.literal_prefixes related wfT wfS rootT rootS publicByte bound tables argsF argsG writes otherBlocks zeroRel
  let m := Scheduled.model programT programS allowed scalarRel resultRel view owners s loc old block
    argFT argFS argGT argGS
  have policy : Policy m peer := entry_policy fresh permitS otherRef publicPeer calleeAway
  have phase : Phase m (entryT m baseT) (entryS m baseS) :=
    .reserved (.call reserved.programs.argsF) reserved.world reserved.site
  obtain ⟨stepsT, stableT, newT⟩ := Pool.insert_store (k := 1) (.integer 2) (.val [])
    policy.protectedBlock policy.pointerBlock permitT entryT' (by decide)
  obtain ⟨stepsS, stableS, newS⟩ := Pool.insert_store (k := 1) (.integer 2) (.val [])
    policy.protectedBlock policy.pointerBlock permitS entryS' (by decide)
  have keptT := (Access.transport (v := .integer 2) otherRef policy.pointerBlock beforeT entryT').2
  have keptS := (Access.transport (v := .integer 2) otherRef policy.pointerBlock beforeS entryS').2
  have phase' := PhaseScheduler.Peer.overwrite_phase policy.toSeparate written
    (keptT.heap.trans beforeT) (keptS.heap.trans beforeS) phase
  exact ⟨block, overwrite baseT peer.location (.integer 2), overwrite baseS peer.location (.integer 2),
    policy, reserved.programs, stepsT, stepsS, newT, newS,
    ⟨_, _, _, _, rfl, rfl, phase', .bind .done, stableT, stableS⟩⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client
