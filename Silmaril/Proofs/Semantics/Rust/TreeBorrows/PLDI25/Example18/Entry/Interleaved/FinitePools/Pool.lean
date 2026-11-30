module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Main
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Replay
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open PhaseScheduler (Model Slot RelatedPrograms runtimePool)
open PhaseScheduler.Peer (Keeps)
open PhaseScheduler.Peer.Adapter (physicalRank Observes)
open Concurrent (PoolStep PoolSteps PoolSafe Reducible)

theorem finite_peer {m : Model} : PeerMachine m (PeerRelated m.scalarRel) where
  progress := peer_progress
  step := peer_step
  returned := by intro _ _ _ script; cases script; exact ⟨rfl, rfl⟩

theorem caller_admission {m : Model} {grammar : Example18.Pool → Prop}
    (admission : Admission m grammar) : CallerAdmission m (PeerRelated m.scalarRel) grammar where
  entry := admission.entry
  closes := admission.closes
  callerSafe grammar safe lookup := project_safe lookup (admission.restrictSafe grammar safe)

theorem lengthUsing {m : Model} {peerRel : Footprint → Thread → Thread → Prop} {grammar : Example18.Pool → Prop} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    (related : RelatedUsing m peerRel phase grammar footprints t s) : t.threads.length = s.threads.length := by
  obtain ⟨_, _, _, _, frames, _⟩ := related
  exact frames.targetLength.trans frames.sourceLength.symm

private theorem singleton_ready {m : Model} {s : Slot}
    (safe : PoolSafe (Activation.Step m.sourceProgram) (runtimePool s))
    {es : Source.Expr} (eq : s.1 = .inl es) :
    Reducible (Activation.Step m.sourceProgram) s.2 es :=
  safe .refl (i := 0) (congrArg some eq)

theorem ordinary {m : Model} (programs : RelatedPrograms m) : Caller m (PhaseScheduler.Phase m) where
  progress phase running safe := PhaseScheduler.phase_progress programs phase running (singleton_ready safe)
  step phase running safe := PhaseScheduler.phase_step_effect programs phase running (singleton_ready safe)
  overwrite policy := PhaseScheduler.Peer.overwrite_phase policy.toSeparate
  returned := PhaseScheduler.return_inv

theorem lift_local {program : OpenCall.Program} {n : Nat} {first last : Thread} {s s' : Sparse.State}
    (run : Concurrent.LocalSteps (Activation.Step program) n first s last s') :
    Concurrent.LocalSteps (Scheduled.Step program) n first s last s' := by
  induction run with
  | refl => exact .refl
  | cons edge _ ih => exact .cons (lift_step edge) ih

theorem lift_caller {m : Model} {phase : Slot → Slot → Prop} (caller : Caller m phase) :
    PhysicalCaller m phase (fun s => PoolSafe (Activation.Step m.sourceProgram) (runtimePool s)) := by
  refine ⟨?_, ?_, fun _ => caller.overwrite, caller.returned⟩
  · intro _ _ _ held running safe
    obtain ⟨_, _, edge⟩ := caller.progress held running safe
    exact ⟨_, _, lift_step edge⟩
  · intro _ _ _ _ _ held running safe physical
    have enabled := caller.progress held running safe
    obtain ⟨n, peer, s', run, after, rank, keeps⟩ := caller.step held running safe
      ((Scheduled.activation_step_iff enabled).mp physical)
    exact ⟨n, peer, s', lift_local run, after, rank, fun p _ => keeps p⟩

theorem progressPhysical {m : Model} {peerRel : Footprint → Thread → Thread → Prop} {grammar : Example18.Pool → Prop} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {e : Source.Expr} (peers : PeerMachine m peerRel) {ready : Slot → Prop} (admission : CallerAdmissionFor m peerRel grammar ready) {peerSite : Sparse.Place → Prop} (caller : PhysicalCallerFor m phase ready peerSite)
    (related : RelatedUsing m peerRel phase grammar footprints t s) (safe : grammar s → PoolSafe (Scheduled.Step m.sourceProgram) s)
    (found : t.threads[i]? = some (.inl e)) : Reducible (Scheduled.Step m.targetProgram) t.state e := by
  obtain ⟨mt, ms, foundT, foundS, frames, main⟩ := related
  cases i with
  | zero =>
    have same : mt = .inl e := Option.some.inj (foundT.symm.trans found)
    subst mt
    rcases main with ⟨_, pre⟩ | ⟨phase, admitted⟩
    · exact prefix_ready pre
    · exact caller.progress phase rfl (admission.callerSafe admitted (safe admitted) foundS)
  | succ j =>
    obtain ⟨p, atPlace⟩ := lookup_peer frames found
    obtain ⟨_, _, atTarget, _, script, pt, _⟩ := frames.atPeer atPlace
    cases Option.some.inj (atTarget.symm.trans found)
    exact peers.progress pt script

private theorem update_main {peerRel : Footprint → Thread → Thread → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    {nextT nextS : Thread} {t' s' : Sparse.State}
    (frames : FramesFor peerRel footprints t s)
    (keep : ∀ {j : Nat} {footprint : Footprint}, footprints[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint → Keeps p t.state t' ∧ Keeps p s.state s') :
    FramesFor peerRel footprints (t.replace 0 nextT t') (s.replace 0 nextS s') ∧
      KeepsOthers footprints 0 t s (t.replace 0 nextT t') (s.replace 0 nextS s') :=
  update_frames frames (fun {_ _} atPlace _ {_} hp => keep atPlace hp) (fun _ impossible => (Nat.succ_ne_zero _ impossible).elim)

theorem match_stepPhysical {m : Model} {peerRel : Footprint → Thread → Thread → Prop} {grammar : Example18.Pool → Prop} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s t' : Example18.Pool}
    {i : Nat} (peers : PeerMachine m peerRel) {ready : Slot → Prop} (admission : CallerAdmissionFor m peerRel grammar ready) {peerSite : Sparse.Place → Prop} (caller : PhysicalCallerFor m phase ready peerSite) (policy : Policy m footprints)
    (permitted : ∀ {j : Nat} {footprint : Footprint} {p : Sparse.Place},
      footprints[j]? = some footprint → p ∈ footprint → peerSite p)
    (related : RelatedUsing m peerRel phase grammar footprints t s) (safe : grammar s → PoolSafe (Scheduled.Step m.sourceProgram) s)
    (step : PoolStep (Scheduled.Step m.targetProgram) t i t') :
    ∃ n s', PoolSteps (Scheduled.Step m.sourceProgram) s (List.replicate n i) s' ∧
      RelatedUsing m peerRel phase grammar footprints t' s' ∧ KeepsOthers footprints i t s t' s' ∧
      (n = 0 → physicalRank t' i < physicalRank t i) := by
  obtain ⟨mt, ms, foundT, foundS, frames, main⟩ := related
  cases step with
  | @run e next state found actual =>
    cases i with
    | zero =>
      have same : mt = .inl e := Option.some.inj (foundT.symm.trans found)
      subst mt
      rcases main with ⟨_, pre⟩ | ⟨phase, admitted⟩
      · obtain ⟨_, _, localRun, residual, keep⟩ := prefix_main pre actual
        obtain ⟨frames', inactive⟩ := update_main (nextT := next) frames (fun {_ _} atPlace {p} hp =>
          let ⟨_, _, _, _, _, pt, ps⟩ := frames.atPeer atPlace
          keep p (policy.permit atPlace hp) (pt p hp) (ps p hp))
        exact ⟨1, _, localRun.toPool foundS,
          at_prefixUsing admission (replace_selected found) (replace_selected foundS) frames' residual, inactive, nofun⟩
      · have localSafe := admission.callerSafe admitted (safe admitted) foundS
        obtain ⟨n, _, _, localRun, phase', rank, keep⟩ := caller.step phase rfl localSafe actual
        have run := localRun.toPool foundS
        have grammar' : grammar _ := admission.closes admitted run
        obtain ⟨frames', inactive⟩ := update_main (nextT := next) frames (fun {_ _} atPlace {p} hp =>
          let ⟨_, _, _, _, _, pt, ps⟩ := frames.atPeer atPlace
          keep p (permitted atPlace hp) (policy.permit atPlace hp) (pt p hp).unprotected (ps p hp).unprotected)
        refine ⟨n, _, run,
          ⟨_, _, replace_selected found, replace_selected foundS, frames', .inr ⟨phase', grammar'⟩⟩, inactive, ?_⟩
        intro zero
        simpa [physicalRank, replace_selected found, found] using rank zero
    | succ j =>
      obtain ⟨p, atPlace⟩ := lookup_peer frames found
      obtain ⟨pt, ps, atTarget, atSource, script, permitT, permitS⟩ := frames.atPeer atPlace
      have same : pt = .inl e := Option.some.inj (atTarget.symm.trans found)
      subst pt
      obtain ⟨nextS, stateS, localRun, script', effect⟩ := peers.step script permitT permitS actual
      have run := localRun.toPool atSource
      have keep {k : Nat} {other : Footprint} (atOther : footprints[k]? = some other)
          (ne : k + 1 ≠ j + 1) {q : Sparse.Place} (hq : q ∈ other) :
          Keeps q t.state state ∧ Keeps q s.state stateS :=
        effect_other effect (fun _ hp => policy.disjoint atOther atPlace (fun h => ne (congrArg Nat.succ h)) hq hp)
      have selected {k : Nat} {other : Footprint} (atOther : footprints[k]? = some other)
          (eq : k + 1 = j + 1) :
          peerRel other next nextS ∧ Permits other state ∧ Permits other stateS := by
        have sameIndex := Nat.succ.inj eq
        subst k
        cases Option.some.inj (atPlace.symm.trans atOther)
        exact ⟨script', effect_own effect permitT permitS⟩
      obtain ⟨frames', inactive⟩ := update_frames frames keep selected
      have mainT := (replace_other (i := j + 1) (j := 0) (next := next) (state := state)
        (Ne.symm (Nat.succ_ne_zero _))).trans foundT
      have mainS := (replace_other (i := j + 1) (j := 0) (next := nextS) (state := stateS)
        (Ne.symm (Nat.succ_ne_zero _))).trans foundS
      refine ⟨1, _, run, ⟨mt, ms, mainT, mainS, frames', ?_⟩, inactive, nofun⟩
      rcases main with ⟨n, pre⟩ | ⟨phase, admitted⟩
      · exact .inl ⟨n, prefix_effectUsing (fun hp => caller.overwrite (permitted atPlace hp)) (fun {_} hp => policy.permit atPlace hp) effect permitT permitS pre⟩
      · exact .inr ⟨phase_effectUsing (fun hp => caller.overwrite (permitted atPlace hp)) (fun {_} hp => policy.permit atPlace hp) effect permitT permitS phase,
          admission.closes admitted run⟩

theorem progressUsing {m : Model} {peerRel : Footprint → Thread → Thread → Prop} {grammar : Example18.Pool → Prop} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {e : Source.Expr} (peers : PeerMachine m peerRel) (admission : CallerAdmission m peerRel grammar) (caller : Caller m phase)
    (related : RelatedUsing m peerRel phase grammar footprints t s) (safe : grammar s → PoolSafe (Scheduled.Step m.sourceProgram) s)
    (found : t.threads[i]? = some (.inl e)) : Reducible (Scheduled.Step m.targetProgram) t.state e :=
  progressPhysical peers admission (lift_caller caller) related safe found

theorem match_stepUsing {m : Model} {peerRel : Footprint → Thread → Thread → Prop} {grammar : Example18.Pool → Prop} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s t' : Example18.Pool}
    {i : Nat} (peers : PeerMachine m peerRel) (admission : CallerAdmission m peerRel grammar) (caller : Caller m phase) (policy : Policy m footprints)
    (related : RelatedUsing m peerRel phase grammar footprints t s) (safe : grammar s → PoolSafe (Scheduled.Step m.sourceProgram) s)
    (step : PoolStep (Scheduled.Step m.targetProgram) t i t') :
    ∃ n s', PoolSteps (Scheduled.Step m.sourceProgram) s (List.replicate n i) s' ∧
      RelatedUsing m peerRel phase grammar footprints t' s' ∧ KeepsOthers footprints i t s t' s' ∧
      (n = 0 → physicalRank t' i < physicalRank t i) :=
  match_stepPhysical peers admission (lift_caller caller) policy (fun _ _ => trivial) related safe step

theorem returnsUsing {m : Model} {peerRel : Footprint → Thread → Thread → Prop} {grammar : Example18.Pool → Prop} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    (peers : PeerMachine m peerRel) {i : Nat} {v : Source.Result} (observe : ∀ {t s : Slot} {v : Source.Result}, phase t s → t.1 = .inr v →
      v = .val [] ∧ s.1 = .inr (.val []) ∧ PhaseScheduler.PostExit m t.2 s.2)
    (related : RelatedUsing m peerRel phase grammar footprints t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w := by
  obtain ⟨mt, ms, foundT, foundS, frames, main⟩ := related
  cases i with
  | zero =>
    have same : mt = .inr v := Option.some.inj (foundT.symm.trans found)
    subst mt
    rcases main with ⟨_, pre⟩ | ⟨phase, _⟩
    · cases pre with
      | pair preT _ _ => cases preT
    · obtain ⟨empty, source, post⟩ := observe phase rfl
      exact ⟨.val [], foundS.trans (congrArg some source), empty, rfl, fun _ => post⟩
  | succ j =>
    obtain ⟨p, atPlace⟩ := lookup_peer frames found
    obtain ⟨pt, _, atTarget, atSource, script, _, _⟩ := frames.atPeer atPlace
    have same : pt = .inr v := Option.some.inj (atTarget.symm.trans found)
    subst pt
    obtain ⟨value, result⟩ := peers.returned script
    exact ⟨.val [], atSource.trans (congrArg some result), value, rfl, fun impossible => Nat.noConfusion impossible⟩

theorem lengthWith {m : Model} {grammar : Example18.Pool → Prop} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    (related : RelatedWith m phase grammar footprints t s) : t.threads.length = s.threads.length :=
  lengthUsing related

theorem progressWith {m : Model} {grammar : Example18.Pool → Prop} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {e : Source.Expr} (admission : Admission m grammar) (caller : Caller m phase)
    (related : RelatedWith m phase grammar footprints t s) (safe : grammar s → PoolSafe (Scheduled.Step m.sourceProgram) s)
    (found : t.threads[i]? = some (.inl e)) : Reducible (Scheduled.Step m.targetProgram) t.state e :=
  progressUsing finite_peer (caller_admission admission) caller related safe found

theorem match_stepWith {m : Model} {grammar : Example18.Pool → Prop} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s t' : Example18.Pool}
    {i : Nat} (admission : Admission m grammar) (caller : Caller m phase) (policy : Policy m footprints)
    (related : RelatedWith m phase grammar footprints t s) (safe : grammar s → PoolSafe (Scheduled.Step m.sourceProgram) s)
    (step : PoolStep (Scheduled.Step m.targetProgram) t i t') :
    ∃ n s', PoolSteps (Scheduled.Step m.sourceProgram) s (List.replicate n i) s' ∧
      RelatedWith m phase grammar footprints t' s' ∧ KeepsOthers footprints i t s t' s' ∧
      (n = 0 → physicalRank t' i < physicalRank t i) :=
  match_stepUsing finite_peer (caller_admission admission) caller policy related safe step

theorem returnsWith {m : Model} {grammar : Example18.Pool → Prop} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {v : Source.Result} (observe : ∀ {t s : Slot} {v : Source.Result}, phase t s → t.1 = .inr v →
      v = .val [] ∧ s.1 = .inr (.val []) ∧ PhaseScheduler.PostExit m t.2 s.2)
    (related : RelatedWith m phase grammar footprints t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w :=
  returnsUsing finite_peer observe related found

theorem length {m : Model} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    (related : RelatedFor m phase footprints t s) : t.threads.length = s.threads.length :=
  lengthWith related

theorem progress_of_grammar {m : Model} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {e : Source.Expr} (programs : RelatedPrograms m) (caller : Caller m phase)
    (related : RelatedFor m phase footprints t s) (safe : SourceGrammar m s → PoolSafe (Scheduled.Step m.sourceProgram) s)
    (found : t.threads[i]? = some (.inl e)) : Reducible (Scheduled.Step m.targetProgram) t.state e :=
  progressWith (ordinary_admission programs) caller related safe found

theorem match_step_of_grammar {m : Model} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s t' : Example18.Pool}
    {i : Nat} (programs : RelatedPrograms m) (caller : Caller m phase) (policy : Policy m footprints)
    (related : RelatedFor m phase footprints t s) (safe : SourceGrammar m s → PoolSafe (Scheduled.Step m.sourceProgram) s)
    (step : PoolStep (Scheduled.Step m.targetProgram) t i t') :
    ∃ n s', PoolSteps (Scheduled.Step m.sourceProgram) s (List.replicate n i) s' ∧
      RelatedFor m phase footprints t' s' ∧ KeepsOthers footprints i t s t' s' ∧
      (n = 0 → physicalRank t' i < physicalRank t i) :=
  match_stepWith (ordinary_admission programs) caller policy related safe step

theorem returns {m : Model} {phase : Slot → Slot → Prop} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {v : Source.Result} (observe : ∀ {t s : Slot} {v : Source.Result}, phase t s → t.1 = .inr v →
      v = .val [] ∧ s.1 = .inr (.val []) ∧ PhaseScheduler.PostExit m t.2 s.2)
    (related : RelatedFor m phase footprints t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w :=
  returnsWith observe related found

theorem returnsOrdinary {m : Model} {footprints : List Footprint} {t s : Example18.Pool}
    {i : Nat} {v : Source.Result} (related : Related m footprints t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w :=
  returns PhaseScheduler.return_inv related found

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
