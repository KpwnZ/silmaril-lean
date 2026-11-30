module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Congruence.Defs
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Parallel
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Bind
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Family

public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w x y z a r d

variable {Store : Type u} {A : Type v} {B : Type w}
variable {X : Type x} {Y : Type y} {Z : Type z} {W : Type a}
variable {p : Machine Store X A} {q : Machine Store Y A}
variable {m : Machine Store Z B} {n : Machine Store W B}

/-- Match one scheduled branch at a time while the other branch waits. -/
@[expose] def Machine.WeakSimulation.parallel
    (left : Machine.WeakSimulation.{u,v,x,y,r} p q)
    (right : Machine.WeakSimulation.{u,w,z,a,d} m n) :
    Machine.WeakSimulation.{u,max v w,max x z,max y a,max r d} (p.parallel m) (q.parallel n) where
  Rank := left.Rank × right.Rank
  decrease := Prod.Lex left.decrease right.decrease
  wellFounded := (Prod.lex ⟨_, left.wellFounded⟩ ⟨_, right.wellFounded⟩).wf
  relates := fun rank x y => left.relates rank.1 x.1 y.1 ∧ right.relates rank.2 x.2 y.2
  step := by
    intro _ _ _ _ _ _ _ related hs hr
    exact Proofs.Semantics.Brookes.Divergence.Simulation.parallel_step left right related hs hr
  returns := by
    intro _ _ _ _ related returned s
    exact Proofs.Semantics.Brookes.Divergence.Simulation.parallel_returns left right related returned s

/-- The continuation dispatch advances both machines to related entries. Its
target path includes the dispatch step, so the new phase may start at any rank. -/
@[expose] def Machine.WeakSimulation.bind
    (first : Machine.WeakSimulation.{u,v,x,y,r} p q)
    (next : Machine.WeakSimulation.{u,w,z,a,d} m n)
    (enterP : A → Z) (enterQ : A → W)
    (entries : ∀ value, ∃ rank, next.relates rank (enterP value) (enterQ value)) :
    Machine.WeakSimulation.{u,w,max x z,max y a,max r d} (p.bind m enterP) (q.bind n enterQ) where
  Rank := first.Rank ⊕ next.Rank
  decrease := Sum.Lex first.decrease next.decrease
  wellFounded := Sum.lex_wf first.wellFounded next.wellFounded
  relates := BindRel first.relates next.relates
  step := by
    intro _ _ _ _ _ _ _ related hs hr
    exact Proofs.Semantics.Brookes.Divergence.Simulation.bind_step first next entries related hs hr
  returns := by
    intro _ _ _ _ related returned s
    exact Proofs.Semantics.Brookes.Divergence.Simulation.bind_returns first next related returned s

/-- Compare indexed machines by matching controls from the same family member. -/
@[expose] def Machine.WeakSimulation.indexed
    {L : A → Type x} {R : A → Type y}
    {left : (value : A) → Machine Store (L value) B}
    {right : (value : A) → Machine Store (R value) B}
    (family : (value : A) → Machine.WeakSimulation.{u,w,x,y,r} (left value) (right value)) :
    Machine.WeakSimulation.{u,w,max v x,max v y,max v r} (Machine.indexed left) (Machine.indexed right) where
  Rank := PSigma fun value => (family value).Rank
  decrease := PSigma.Lex emptyWf.rel fun value => (family value).decrease
  wellFounded := (PSigma.lex emptyWf (fun value => ⟨_, (family value).wellFounded⟩)).wf
  relates := FamilyRel fun value => (family value).relates
  step := by
    intro _ _ _ _ _ _ _ related hs hr
    exact Proofs.Semantics.Brookes.Divergence.Simulation.indexed_step family related hs hr
  returns := by
    intro _ _ _ _ related returned s
    exact Proofs.Semantics.Brookes.Divergence.Simulation.indexed_returns family related returned s

/-- Match each feedback dispatch by a target dispatch into the same family
member. An empty match can occur only within a member. -/
@[expose] def Machine.WeakSimulation.feedback
    {L : A → Type x} {R : A → Type y}
    {left : (value : A) → Machine Store (L value) (B ⊕ A)}
    {right : (value : A) → Machine Store (R value) (B ⊕ A)}
    (family : (value : A) → Machine.WeakSimulation.{u,max w v,x,y,r} (left value) (right value))
    (enterP : (value : A) → L value) (enterQ : (value : A) → R value)
    (entries : ∀ value, ∃ rank, (family value).relates rank (enterP value) (enterQ value)) :
    Machine.WeakSimulation.{u,w,max v x,max v y,max v r}
      (Machine.feedback left enterP) (Machine.feedback right enterQ) where
  Rank := PSigma fun value => (family value).Rank
  decrease := PSigma.Lex emptyWf.rel fun value => (family value).decrease
  wellFounded := (PSigma.lex emptyWf (fun value => ⟨_, (family value).wellFounded⟩)).wf
  relates := FamilyRel fun value => (family value).relates
  step := by
    intro _ _ _ _ _ _ _ related hs hr
    exact Proofs.Semantics.Brookes.Divergence.Simulation.feedback_step family entries related hs hr
  returns := by
    intro _ _ _ _ related returned s
    exact Proofs.Semantics.Brookes.Divergence.Simulation.feedback_returns family related returned s

/-- Compare machine iteration by lifting the seed and body simulations through
bind and feedback. -/
@[expose] def Machine.WeakSimulation.iterateMachines
    {L : A → Type z} {R : A → Type a}
    {left : (value : A) → Machine Store (L value) (B ⊕ A)}
    {right : (value : A) → Machine Store (R value) (B ⊕ A)}
    (seed : Machine.WeakSimulation.{u,v,x,y,r} p q)
    (family : (value : A) → Machine.WeakSimulation.{u,max w v,z,a,d} (left value) (right value))
    (enterP : (value : A) → L value) (enterQ : (value : A) → R value)
    (entries : ∀ value, ∃ rank, (family value).relates rank (enterP value) (enterQ value)) :
    Machine.WeakSimulation.{u,w,max x v z,max y v a,max r v d}
      (p.iterateMachines left enterP) (q.iterateMachines right enterQ) :=
  seed.bind (Machine.WeakSimulation.feedback family enterP enterQ entries)
    (fun value => ⟨value, enterP value⟩) (fun value => ⟨value, enterQ value⟩)
    (fun value => let ⟨rank, related⟩ := entries value; ⟨⟨value, rank⟩, .member related⟩)

end Silmaril.Semantics.Brookes.Divergence
