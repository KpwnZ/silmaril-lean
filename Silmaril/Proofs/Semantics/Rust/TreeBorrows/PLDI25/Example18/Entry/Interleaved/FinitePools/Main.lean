module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open PhaseScheduler (Model Slot RelatedPrograms entryS)
open PhaseScheduler.Peer (Keeps StablePermit)
open OpenCall (overwrite)
open Concurrent (PoolSafe Reducible)

private theorem entry_tail {program : OpenCall.Program} {ref cell : Block} {n : Nat}
    {e : Source.Expr} {t t' : Sparse.State} {next : Thread} {last : Slot}
    (pre : Prefix program ref cell (n + 1) (.inl e, t) last)
    (step : Scheduled.Step program t e next t') : Prefix program ref cell n (next, t') last := by
  cases pre with
  | advance planned tail =>
    obtain ⟨out, actual, rfl⟩ := step
    obtain ⟨k, redex, reduct, h, j, rule⟩ := planned
    have same := Scheduled.primitive_unique ⟨k, redex, reduct, h, j, rule.1⟩ actual
    cases same
    exact tail

theorem prefix_main {m : Model} {phase : Slot → Slot → Prop} {n : Nat} {e : Source.Expr}
    {t t' : Sparse.State} {s : Slot} {next : Thread}
    (pre : PrefixPairFor m phase (n + 1) (.inl e, t) s)
    (step : Scheduled.Step m.targetProgram t e next t') :
    ∃ peer s', Concurrent.LocalSteps (Scheduled.Step m.sourceProgram) 1 s.1 s.2 peer s' ∧
      PrefixPairFor m phase n (next, t') (peer, s') ∧
      ∀ p, PhaseScheduler.Peer.Policy m p → StablePermit p t → StablePermit p s.2 →
        Keeps p t t' ∧ Keeps p s.2 s' := by
  cases pre with
  | pair preT preS phase =>
    have tailT := entry_tail preT step
    cases preS with
    | advance checked tailS =>
      have edge := Interleaved.Pool.edge checked
      refine ⟨_, _, .cons edge .refl, .pair tailT tailS phase, ?_⟩
      intro p policy pt ps
      exact ⟨(Interleaved.advance policy.protectedBlock policy.pointerBlock pt preT rfl step).2.1,
        (Interleaved.advance policy.protectedBlock policy.pointerBlock ps (.advance checked tailS) rfl edge).2.1⟩

theorem prefix_ready {m : Model} {phase : Slot → Slot → Prop} {n : Nat} {e : Source.Expr} {t : Sparse.State} {s : Slot}
    (pre : PrefixPairFor m phase (n + 1) (.inl e, t) s) : Reducible (Scheduled.Step m.targetProgram) t e := by
  cases pre with
  | pair preT _ _ =>
    cases preT with
    | advance checked _ => exact ⟨_, _, Interleaved.Pool.edge checked⟩

theorem prefix_effectUsing {m : Model} {phase : Slot → Slot → Prop} {footprint : Footprint} {n : Nat} {mt ms : Thread}
    {t s t' s' : Sparse.State}
    (overwritePhase : ∀ {a b : Slot} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar},
      p ∈ footprint → PhaseScheduler.Peer.Policy m p → m.scalarRel v w →
      a.2.heap p.location = some oldT → b.2.heap p.location = some oldS → phase a b →
      phase (a.1, overwrite a.2 p.location v) (b.1, overwrite b.2 p.location w))
    (policy : ∀ {p : Sparse.Place}, p ∈ footprint → PhaseScheduler.Peer.Policy m p)
    (effect : PeerEffect m.scalarRel footprint t s t' s') (pt : Permits footprint t) (ps : Permits footprint s)
    (pre : PrefixPairFor m phase n (mt, t) (ms, s)) : PrefixPairFor m phase n (mt, t') (ms, s') := by
  cases effect with
  | idle => exact pre
  | @store v w p member values =>
    cases pre with
    | pair preT preS phase =>
      obtain ⟨_, byteT⟩ := (pt p member).allocated
      obtain ⟨_, byteS⟩ := (ps p member).allocated
      have atPlace := policy member
      obtain ⟨preT', keptT⟩ := Interleaved.transport (v := v)
        atPlace.protectedBlock atPlace.pointerBlock byteT preT
      obtain ⟨preS', keptS⟩ := Interleaved.transport (v := w)
        atPlace.protectedBlock atPlace.pointerBlock byteS preS
      exact .pair preT' preS' (overwritePhase member atPlace values
        (keptT.heap.trans byteT) (keptS.heap.trans byteS) phase)

theorem phase_effectUsing {m : Model} {phase : Slot → Slot → Prop} {footprint : Footprint} {mt ms : Thread} {t s t' s' : Sparse.State}
    (overwritePhase : ∀ {a b : Slot} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar},
      p ∈ footprint → PhaseScheduler.Peer.Policy m p → m.scalarRel v w →
      a.2.heap p.location = some oldT → b.2.heap p.location = some oldS → phase a b →
      phase (a.1, overwrite a.2 p.location v) (b.1, overwrite b.2 p.location w))
    (policy : ∀ {p : Sparse.Place}, p ∈ footprint → PhaseScheduler.Peer.Policy m p)
    (effect : PeerEffect m.scalarRel footprint t s t' s') (pt : Permits footprint t) (ps : Permits footprint s)
    (before : phase (mt, t) (ms, s)) : phase (mt, t') (ms, s') := by
  cases effect with
  | idle => exact before
  | @store _ _ p member values =>
    obtain ⟨_, byteT⟩ := (pt p member).allocated
    obtain ⟨_, byteS⟩ := (ps p member).allocated
    exact overwritePhase member (policy member) values byteT byteS before

theorem prefix_effect {m : Model} {phase : Slot → Slot → Prop} {footprint : Footprint} {n : Nat} {mt ms : Thread}
    {t s t' s' : Sparse.State}
    (caller : Caller m phase)
    (policy : ∀ {p : Sparse.Place}, p ∈ footprint → PhaseScheduler.Peer.Policy m p)
    (effect : PeerEffect m.scalarRel footprint t s t' s') (pt : Permits footprint t) (ps : Permits footprint s)
    (pre : PrefixPairFor m phase n (mt, t) (ms, s)) : PrefixPairFor m phase n (mt, t') (ms, s') :=
  prefix_effectUsing (fun _ => caller.overwrite) policy effect pt ps pre

theorem phase_effect {m : Model} {phase : Slot → Slot → Prop} {footprint : Footprint} {mt ms : Thread} {t s t' s' : Sparse.State}
    (caller : Caller m phase)
    (policy : ∀ {p : Sparse.Place}, p ∈ footprint → PhaseScheduler.Peer.Policy m p)
    (effect : PeerEffect m.scalarRel footprint t s t' s') (pt : Permits footprint t) (ps : Permits footprint s)
    (before : phase (mt, t) (ms, s)) : phase (mt, t') (ms, s') :=
  phase_effectUsing (fun _ => caller.overwrite) policy effect pt ps before

private theorem script_grammar {m : Model} {footprint : Footprint} {eT eS : Source.Expr}
    (script : Script m.scalarRel footprint eT eS) : Scheduled.SourceContinuation m eS := by
  induction script with
  | done => trivial
  | write _ _ _ ih => exact ⟨rfl, ⟨trivial, trivial⟩, ih⟩

theorem peer_grammar {m : Model} {footprint : Footprint} {peerT : Thread}
    {e : Source.Expr} (script : PeerRelated m.scalarRel footprint peerT (.inl e)) :
    Scheduled.SourceContinuation m e := by
  cases script with
  | write _ _ tail => exact ⟨rfl, ⟨trivial, trivial⟩, script_grammar tail⟩
  | bind tail => exact ⟨rfl, trivial, script_grammar tail⟩

private theorem ordinary_entry_grammar {m : Model} {footprints : List Footprint} {t s : Example18.Pool}
    (lookupS : s.threads[0]? = some (entryS m s.state).1) (frames : Frames m.scalarRel footprints t s) :
    SourceGrammar m s := by
  intro i e running
  cases i with
  | zero =>
    have idlePeer : PhaseScheduler.Peer.Related m.scalarRel ⟨m.loc, m.via, 1⟩
        (.inr (.val [])) (.inr (.val [])) := .done
    exact Interleaved.reserved_peer_grammar idlePeer (s := s.state) (i := 0) (lookupS.symm.trans running)
  | succ j =>
    have bound := (List.getElem?_eq_some_iff.mp running).choose
    rw [frames.sourceLength] at bound
    obtain ⟨p, atPlace⟩ : ∃ p, footprints[j]? = some p :=
      ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
    obtain ⟨_, peerS, _, found, script, _, _⟩ := frames.atPeer atPlace
    cases Option.some.inj (found.symm.trans running)
    exact peer_grammar script

theorem ordinary_admission {m : Model} (programs : RelatedPrograms m) :
    Admission m (SourceGrammar m) where
  entry := ordinary_entry_grammar
  closes grammar run := (Interleaved.transport_suffix programs grammar run).2
  restrictSafe grammar safe := Interleaved.source_handoff_safe programs .refl grammar safe

theorem at_prefixUsing {m : Model} {peerRel : Footprint → Thread → Thread → Prop} {grammar : Example18.Pool → Prop} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    {ready : Slot → Prop} (admission : CallerAdmissionFor m peerRel grammar ready) {mt ms : Thread} {n : Nat} (lookupT : t.threads[0]? = some mt) (lookupS : s.threads[0]? = some ms)
    (frames : FramesFor peerRel footprints t s) (pre : PrefixPairFor m phase n (mt, t.state) (ms, s.state)) :
    RelatedUsing m peerRel phase grammar footprints t s := by
  refine ⟨mt, ms, lookupT, lookupS, frames, ?_⟩
  cases n with
  | succ n => exact .inl ⟨n, pre⟩
  | zero =>
    cases pre with
    | pair preT preS phase =>
      cases preT
      cases preS
      exact .inr ⟨phase, admission.entry lookupS frames⟩

theorem at_prefix {m : Model} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    {mt ms : Thread} {n : Nat} (lookupT : t.threads[0]? = some mt) (lookupS : s.threads[0]? = some ms)
    (frames : Frames m.scalarRel footprints t s) (pre : PrefixPairFor m phase n (mt, t.state) (ms, s.state)) :
    RelatedFor m phase footprints t s := by
  refine ⟨mt, ms, lookupT, lookupS, frames, ?_⟩
  cases n with
  | succ n => exact .inl ⟨n, pre⟩
  | zero =>
    cases pre with
    | pair preT preS phase =>
      cases preT
      cases preS
      exact .inr ⟨phase, ordinary_entry_grammar lookupS frames⟩

theorem post_safe {m : Model} {s : Example18.Pool} (programs : RelatedPrograms m)
    (grammar : SourceGrammar m s) (safe : PoolSafe (Scheduled.Step m.sourceProgram) s) :
    PoolSafe (Activation.Step m.sourceProgram) s :=
  Interleaved.source_handoff_safe programs .refl grammar safe

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
