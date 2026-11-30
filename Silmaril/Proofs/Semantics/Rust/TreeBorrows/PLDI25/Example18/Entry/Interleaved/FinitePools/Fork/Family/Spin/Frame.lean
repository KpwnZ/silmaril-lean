module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Frame

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family (Plans mask)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin
open PhaseScheduler (Model PostExit)
open OpenCall (overwrite)

theorem park_length (site : Site) (p : Pool) :
    (park site p).threads.length = p.threads.length := List.length_set

theorem park_other (site : Site) (p : Pool) {i : Nat} (other : i ≠ site.peer + 1) :
    (park site p).threads[i]? = p.threads[i]? := List.getElem?_set_ne other.symm

theorem park_self (site : Site) {p : Pool} (bound : site.peer + 1 < p.threads.length) :
    (park site p).threads[site.peer + 1]? = some (.inr (.val [])) := List.getElem?_set_self bound

theorem park_replace (site : Site) (p : Pool) (i : Nat) (next : Thread) (s : Sparse.State) :
    park site (p.replace i next s) =
      (park site p).replace i (if i = site.peer + 1 then .inr (.val []) else next) s := by
  by_cases same : i = site.peer + 1
  · subst i
    simp [park, Concurrent.Pool.replace, List.set_set]
  · simp only [park, Concurrent.Pool.replace, ite_eq_right (fun h => False.elim (same h)), List.set_comm _ _ same]

theorem park_append (site : Site) (p : Pool) {i : Nat} (other : i ≠ site.peer + 1)
    (bound : site.peer + 1 < p.threads.length) (next : Thread) (child : Source.Expr) :
    park site (replaceAndAppend p i next p.state [child]) =
      replaceAndAppend (park site p) i next p.state [child] := by
  have inSet : site.peer + 1 < (p.threads.set i next).length := by simpa using bound
  simp only [park, replaceAndAppend, Concurrent.Pool.replace, List.map_singleton, List.set_append_left _ _ inSet,
    List.set_comm _ _ other]

theorem parked_framed_lengths {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (framed : Aliases.Related m fs (mask plans (park site t)) (mask plans (park site s))) :
    t.threads.length = fs.length + 1 ∧ s.threads.length = fs.length + 1 := by
  obtain ⟨_, _, _, _, frames, _⟩ := framed
  exact ⟨by simpa only [Family.mask_length, park_length] using frames.targetLength,
    by simpa only [Family.mask_length, park_length] using frames.sourceLength⟩

theorem parked_family_lengths {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (related : Family.Related m fs plans (park site t) (park site s)) :
    t.threads.length = fs.length + 1 ∧ s.threads.length = fs.length + 1 :=
  parked_framed_lengths related.framed

theorem pool_lengths {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (related : Related m site fs plans t s) :
    t.threads.length = fs.length + 1 ∧ s.threads.length = fs.length + 1 :=
  parked_family_lengths related.family

theorem frames_returned {m : Model} {fs : List Footprint} {t s : Pool}
    (frames : Frames m.scalarRel fs t s) (mainT : t.threads[0]? = some (.inr (.val [])))
    (mainS : s.threads[0]? = some (.inr (.val []))) (post : PostExit m t.state s.state) :
    Aliases.Related m fs t s := by
  refine ⟨_, _, mainT, mainS, frames, .inr ⟨.later (.returned post), ?_⟩⟩
  intro i e found
  cases i with
  | zero =>
    rw [mainS] at found
    cases found
  | succ j =>
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [frames.sourceLength] at bound
    have atPlace : ∃ f, fs[j]? = some f := ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
    obtain ⟨f, atPlace⟩ := atPlace
    obtain ⟨_, _, _, atPeer, paired, _, _⟩ := frames.atPeer atPlace
    cases Option.some.inj (atPeer.symm.trans found)
    exact Fork.peer_grammar paired

theorem post_effect {m : Model} {fs : List Footprint} {j : Nat} {f : Footprint}
    {t s t' s' : Sparse.State} (policy : Policy m fs) (atPlace : fs[j]? = some f)
    (pt : Permits f t) (ps : Permits f s) (post : PostExit m t s)
    (effect : PeerEffect m.scalarRel f t s t' s') : PostExit m t' s' := by
  cases effect with
  | idle => exact post
  | @store v w p member values =>
    obtain ⟨_, atT⟩ := (pt p member).allocated
    obtain ⟨_, atS⟩ := (ps p member).allocated
    have outside : m.loc ≠ p.location := fun eq =>
      (policy.permit atPlace member).protectedBlock (congrArg Prod.fst eq.symm)
    exact ⟨OpenCall.overwrite_rel post.related atT atS values,
      by simpa [PublicAt, overwrite, outside] using post.publicByte, post.targetEnded, post.sourceEnded⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin
