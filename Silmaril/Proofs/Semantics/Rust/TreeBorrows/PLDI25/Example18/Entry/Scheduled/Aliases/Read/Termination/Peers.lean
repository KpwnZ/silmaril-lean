module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Pool

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
open Example18.Entry.Interleaved.FinitePools (Footprint Frames Script PeerRelated)

private theorem script_code {rel : OpenCall.ScalarRel} {footprint : Footprint} {t s : Source.Expr}
    (script : Script rel footprint t s) : FiniteCode t ∧ FiniteCode s := by
  induction script with
  | done => exact ⟨trivial, trivial⟩
  | write _ _ _ ih => exact ⟨⟨⟨trivial, trivial⟩, ih.1⟩, ⟨⟨trivial, trivial⟩, ih.2⟩⟩

private theorem peer_code {rel : OpenCall.ScalarRel} {footprint : Footprint} {t s : Thread}
    (peer : PeerRelated rel footprint t s) :
    (∀ e, t = .inl e → FiniteCode e) ∧ (∀ e, s = .inl e → FiniteCode e) := by
  cases peer with
  | done => constructor <;> intro _ h <;> cases h
  | write _ _ script =>
    obtain ⟨tCode, sCode⟩ := script_code script
    constructor <;> rintro _ ⟨⟩
    · exact ⟨⟨trivial, trivial⟩, tCode⟩
    · exact ⟨⟨trivial, trivial⟩, sCode⟩
  | bind script =>
    obtain ⟨tCode, sCode⟩ := script_code script
    constructor <;> rintro _ ⟨⟩
    · exact ⟨trivial, tCode⟩
    · exact ⟨trivial, sCode⟩

theorem source_frames_code {rel : OpenCall.ScalarRel} {footprints : List Footprint} {t s : Pool}
    (frames : Frames rel footprints t s)
    (caller : ∀ e, s.threads[0]? = some (.inl e) → FiniteCode e) : FinitePoolCode s := by
  intro i e lookup
  cases i with
  | zero => exact caller e lookup
  | succ i =>
    have within := (List.getElem?_eq_some_iff.mp lookup).1
    rw [frames.sourceLength] at within
    have existsFootprint := List.getElem?_eq_getElem (l := footprints) (Nat.lt_of_succ_lt_succ within)
    obtain ⟨_, _, _, atS, peer, _, _⟩ := frames.atPeer existsFootprint
    exact (peer_code peer).2 e (Option.some.inj (atS.symm.trans lookup))

theorem fixed_peers_bounded {programT programS : OpenCall.Program} {pF pG : Sparse.Place}
    {rel : OpenCall.ScalarRel} {footprints : List Footprint} {t s : Pool}
    (tablesT : ReaderTables programT pF pG) (tablesS : ReaderTables programS pF pG)
    (frames : Frames rel footprints t s)
    (callerT : ∀ e, t.threads[0]? = some (.inl e) → FiniteCode e)
    (callerS : ∀ e, s.threads[0]? = some (.inl e) → FiniteCode e) :
    SelectionBound programT t (poolRank t) ∧ SelectionBound programS s (poolRank s) := by
  have peerAt {i : Nat} (within : i < footprints.length) :
      ∃ tSlot, t.threads[i + 1]? = some tSlot ∧ (∀ e, tSlot = .inl e → FiniteCode e) := by
    obtain ⟨tSlot, _, atT, _, rel, _, _⟩ := frames.atPeer (List.getElem?_eq_getElem within)
    exact ⟨tSlot, atT, (peer_code rel).1⟩
  constructor
  · apply finite_pool_bound tablesT
    intro i e lookup
    cases i with
    | zero => exact callerT e lookup
    | succ i =>
      have within := (List.getElem?_eq_some_iff.mp lookup).1
      rw [frames.targetLength] at within
      obtain ⟨_, atT, code⟩ := peerAt (Nat.lt_of_succ_lt_succ within)
      exact code e (Option.some.inj (atT.symm.trans lookup))
  · exact finite_pool_bound tablesS (source_frames_code frames callerS)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination
