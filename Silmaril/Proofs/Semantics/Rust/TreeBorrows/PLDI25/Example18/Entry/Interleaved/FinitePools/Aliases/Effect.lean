module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Phase
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Main
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open PhaseScheduler (Model RelatedPrograms)

theorem frame_effect {m : Model} {fs : List Footprint} {t s : Pool} {j : Nat} {f : Footprint}
    {nextT nextS : Thread} {stateT stateS : Sparse.State}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Aliases.Related m fs t s)
    (atPlace : fs[j]? = some f) (next : PeerRelated m.scalarRel f nextT nextS)
    (effect : PeerEffect m.scalarRel f t.state s.state stateT stateS) :
    Aliases.Related m fs (t.replace (j + 1) nextT stateT) (s.replace (j + 1) nextS stateS) ∧
      KeepsOthers fs (j + 1) t s (t.replace (j + 1) nextT stateT) (s.replace (j + 1) nextS stateS) := by
  obtain ⟨mt, ms, mainT, mainS, frames, phase⟩ := related
  obtain ⟨_, _, _, _, _, pt, ps⟩ := frames.atPeer atPlace
  obtain ⟨updated, kept⟩ := frame_peer_effect frames policy atPlace next effect
  refine ⟨⟨mt, ms, (kept.1 0 (Nat.zero_ne_add_one _)).1.trans mainT,
    (kept.1 0 (Nat.zero_ne_add_one _)).2.trans mainS, updated, ?_⟩, kept⟩
  rcases phase with ⟨n, pre⟩ | ⟨later, grammar⟩
  · exact .inl ⟨n, prefix_effect (caller programs) (fun member => policy.permit atPlace member) effect pt ps pre⟩
  · refine .inr ⟨phase_effect (caller programs) (fun member => policy.permit atPlace member) effect pt ps later, ?_⟩
    intro i e found
    by_cases selected : i = j + 1
    · subst i
      obtain ⟨_, _, _, old, _, _, _⟩ := frames.atPeer atPlace
      have nextLookup := replace_selected (next := nextS) (state := stateS) old
      cases Option.some.inj (nextLookup.symm.trans found)
      exact peer_grammar next
    · exact grammar ((kept.1 i selected).2.symm.trans found)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases
