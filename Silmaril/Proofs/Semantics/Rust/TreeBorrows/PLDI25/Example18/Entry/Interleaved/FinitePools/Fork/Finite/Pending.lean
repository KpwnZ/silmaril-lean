module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Replay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Frame

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved (SourceGrammar)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Finite
open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (physicalRank Observes)
open Concurrent (PoolStep PoolSteps)

private theorem bound_of_lookup {p : Pool} {i : Nat} {t : Thread}
    (found : p.threads[i]? = some t) : i < p.threads.length := (List.getElem?_eq_some_iff.mp found).1

private theorem mask_bound {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {pt ps ct cs : Source.Expr} {t s : Pool}
    (pending : Pending m fs j parent child pt ps ct cs t s) :
    j + 1 < t.threads.length ∧ j + 1 < s.threads.length :=
  ⟨bound_of_lookup pending.forkT, bound_of_lookup pending.forkS⟩

private theorem masked_related {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {pt ps ct cs : Source.Expr} {t s : Pool}
    (split : Split fs j parent child) (pending : Pending m fs j parent child pt ps ct cs t s) :
    Aliases.Related m fs (mask t (j + 1)) (mask s (j + 1)) := by
  have frames : Frames m.scalarRel fs (mask t (j + 1)) (mask s (j + 1)) := by
    refine ⟨(mask_length ..).trans pending.targetLength, (mask_length ..).trans pending.sourceLength, ?_⟩
    intro k f found
    by_cases selected : k = j
    · subst k
      cases Option.some.inj (split.original.symm.trans found)
      exact ⟨_, _, mask_self (mask_bound pending).1, mask_self (mask_bound pending).2, .done,
        pending.permitT, pending.permitS⟩
    · have apart : k + 1 ≠ j + 1 := fun eq => selected (Nat.succ.inj eq)
      obtain ⟨a, b, atT, atS, peers, permitT, permitS⟩ := pending.others selected found
      exact ⟨a, b, (mask_other t apart).trans atT, (mask_other s apart).trans atS, peers, permitT, permitS⟩
  obtain ⟨a, b, atT, atS, main⟩ := pending.main
  have zeroT := (mask_other t (Nat.zero_ne_add_one j)).trans atT
  have zeroS := (mask_other s (Nat.zero_ne_add_one j)).trans atS
  refine ⟨a, b, zeroT, zeroS, frames, ?_⟩
  rcases main with entry | ⟨phase, grammar⟩
  · exact .inl entry
  · refine .inr ⟨phase, ?_⟩
    intro i e found
    cases i with
    | zero => exact grammar (Option.some.inj (zeroS.symm.trans found))
    | succ k =>
      have bound := bound_of_lookup found
      rw [frames.sourceLength] at bound
      obtain ⟨f, atPlace⟩ : ∃ f, fs[k]? = some f := ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
      obtain ⟨_, _, _, atPeer, peers, _, _⟩ := frames.atPeer atPlace
      cases Option.some.inj (atPeer.symm.trans found)
      exact Fork.peer_grammar peers

private theorem unmask_related {m : Model} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    {pt ps ct cs : Source.Expr} {t s t' s' : Pool}
    (split : Split fs j parent child) (before : Pending m fs j parent child pt ps ct cs t s)
    (after : Aliases.Related m fs (mask t' (j + 1)) (mask s' (j + 1)))
    (keepT : t'.threads[j + 1]? = t.threads[j + 1]?) (keepS : s'.threads[j + 1]? = s.threads[j + 1]?) :
    Pending m fs j parent child pt ps ct cs t' s' := by
  obtain ⟨a, b, atT, atS, frames, main⟩ := after
  obtain ⟨_, _, _, _, _, permitT, permitS⟩ := frames.atPeer split.original
  refine ⟨(mask_length ..).symm.trans frames.targetLength, (mask_length ..).symm.trans frames.sourceLength,
    keepT.trans before.forkT, keepS.trans before.forkS, before.parentScript, before.childScript,
    permitT, permitS, ?_, ?_⟩
  · intro k f other found
    have apart : k + 1 ≠ j + 1 := fun eq => other (Nat.succ.inj eq)
    obtain ⟨peerT, peerS, atPeerT, atPeerS, paired, pt, ps⟩ := frames.atPeer found
    exact ⟨peerT, peerS, (mask_other t' apart).symm.trans atPeerT, (mask_other s' apart).symm.trans atPeerS,
      paired, pt, ps⟩
  · refine ⟨a, b, (mask_other t' (Nat.zero_ne_add_one j)).symm.trans atT,
      (mask_other s' (Nat.zero_ne_add_one j)).symm.trans atS, ?_⟩
    rcases main with entry | ⟨phase, grammar⟩
    · exact .inl entry
    · exact .inr ⟨phase, fun eq => grammar (atS.trans (congrArg some eq))⟩

private theorem ordinary_other {program : OpenCall.Program} {t t' : Pool} {i j : Nat}
    (edge : PoolStep (Scheduled.Step program) t i t') (apart : i ≠ j) :
    t'.threads[j]? = t.threads[j]? := by
  cases edge
  exact List.getElem?_set_ne apart

theorem pending_step {m : Model} {fs : List Footprint} {j i : Nat} {parent child : Footprint}
    {pt ps ct cs : Source.Expr} {t s t' : Pool} {spawned : List Source.Expr}
    (programs : RelatedPrograms m) (policy : Policy m fs) (split : Split fs j parent child)
    (pending : Pending m fs j parent child pt ps ct cs t s) (safe : Safe m.sourceProgram s)
    (apart : i ≠ j + 1) (actual : Step m.targetProgram t i spawned t') :
    spawned = [] ∧ ∃ n s', Steps m.sourceProgram s (List.replicate n i) s' ∧
      Pending m fs j parent child pt ps ct cs t' s' ∧ KeepsOthers fs i t s t' s' ∧
      (n = 0 → physicalRank t' i < physicalRank t i) := by
  have related := masked_related split pending
  have maskedSafe := masked_safe programs (mask_bound pending).2 safe
  obtain ⟨_, found⟩ := selected_lookup actual
  have atMask := (mask_other t apart).trans found
  have ready := Aliases.progress_of_grammar programs related maskedSafe atMask
  have empty := empty_of_ready found ready actual
  subst spawned
  have edge := empty_step_iff.mp actual
  obtain ⟨n, last, run, after, kept, rank⟩ :=
    Aliases.match_step_of_grammar programs policy related maskedSafe (scheduled_mask_edge apart edge)
  obtain ⟨s', steps, rfl, keepS, _⟩ := replay_mask (mask_bound pending).2 run
  have keepT := ordinary_other edge apart
  refine ⟨rfl, n, s', steps, unmask_related split pending after keepT keepS, ?_, ?_⟩
  · refine ⟨?_, kept.2⟩
    intro k notSelected
    by_cases atFork : k = j + 1
    · subst k
      exact ⟨keepT, keepS⟩
    · obtain ⟨lookupT, lookupS⟩ := kept.1 k notSelected
      simpa only [mask_other _ atFork] using And.intro lookupT lookupS
  · simpa only [physicalRank, mask_other _ apart] using rank

theorem pending_progress {m : Model} {fs : List Footprint} {j i : Nat} {parent child : Footprint}
    {pt ps ct cs e : Source.Expr} {t s : Pool}
    (programs : RelatedPrograms m) (split : Split fs j parent child)
    (pending : Pending m fs j parent child pt ps ct cs t s) (safe : Safe m.sourceProgram s)
    (found : t.threads[i]? = some (.inl e)) : ∃ spawned t', Step m.targetProgram t i spawned t' := by
  by_cases selected : i = j + 1
  · subst i
    exact ⟨_, _, fork_selected pending.forkT⟩
  · have related := masked_related split pending
    obtain ⟨_, _, step⟩ := Aliases.progress_of_grammar programs related
      (masked_safe programs (mask_bound pending).2 safe) ((mask_other t selected).trans found)
    exact ⟨[], _, empty_step_iff.mpr (.run found step)⟩

theorem pending_returns {m : Model} {fs : List Footprint} {j i : Nat} {parent child : Footprint}
    {pt ps ct cs : Source.Expr} {v : Source.Result} {t s : Pool}
    (programs : RelatedPrograms m) (split : Split fs j parent child)
    (pending : Pending m fs j parent child pt ps ct cs t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w := by
  have other : i ≠ j + 1 := by
    rintro rfl
    rw [pending.forkT] at found
    cases found
  obtain ⟨w, atS, observed⟩ := Aliases.returns programs (masked_related split pending)
    ((mask_other t other).trans found)
  exact ⟨w, (mask_other s other).symm.trans atS, observed⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite
