module

public import Silmaril.Semantics.NondeterministicTrace.Approximation.Defs
public import Silmaril.Semantics.Elgot.Approximation.Thms
public import Silmaril.Semantics.Categories.Duoidal.Bridges.Kleisli.Defs

public section

namespace Silmaril.Semantics.NondeterministicTrace.Tagged

open Silmaril.Elgot
open Silmaril.Elgot.OrderedKleisli

universe u

variable {W T : Type u} [Monoid W]

local instance (A : Type u) : PartialOrder (Tagged W T A) := outcomeOrder W T A
local instance (A : Type u) : OrderBot (Tagged W T A) := outcomeBot W T A

theorem outcome_bind_monotone_proof : BindMonotone (m := Tagged W T) := by
  intro A B p p' k k' pp kk
  rintro ⟨r,w⟩ observed
  apply mem_bind.2
  rcases mem_bind.1 observed with ⟨t,eq,incomplete⟩ | ⟨a,u,v,seen,rest,word⟩
  · exact .inl ⟨t,eq,pp incomplete⟩
  · exact .inr ⟨a,u,v,pp seen,kk a rest,word⟩

private theorem approx_outcomes {A B : Type u} (f : A → Tagged W T (B ⊕ A)) (n : Nat) (a : A) :
    (bottomApprox f n a).outcomes = (Finite.unfoldLoop (ExceptT.body f))^[n] ⊥ a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [bottomApprox_succ, Function.iterate_succ_apply']
    have continuation (a : A) :
        ofOutcomes (((Finite.unfoldLoop (ExceptT.body f))^[n] ⊥) a) = bottomApprox f n a :=
      outcomes_injective (ih a).symm
    rw [show (⇑(Finite.unfoldLoop (ExceptT.body f))) (((⇑(Finite.unfoldLoop (ExceptT.body f)))^[n]) ⊥) a =
      _ from unfold_eq_bind f _ a]
    simp only [continuation]

private theorem runs_in_approx {A B : Type u} (f : A → Finite W (B ⊕ A))
    {a : A} {b : B} {w : W} (seen : Finite.Runs f a b w) :
    ∃ n : Nat, (b,w) ∈ (Finite.unfoldLoop f)^[n] ⊥ a := by
  induction seen with
  | done stop => exact ⟨1, Or.inl stop⟩
  | @more a next b u v edge tail ih =>
    obtain ⟨n,observe⟩ := ih
    refine ⟨n+1,?_⟩
    rw [Function.iterate_succ_apply']
    exact .inr ⟨next,u,v,edge,observe,rfl⟩

theorem outcome_bottom_iteration_proof : BottomIteration (M := Tagged W T) := by
  intro A B f a
  constructor
  · rintro _ ⟨n,rfl⟩
    induction n generalizing a with
    | zero => exact bot_le
    | succ n ih =>
      change bottomApprox f (n+1) a ≤ iter f a
      rw [bottomApprox_succ]
      have fixed := congrFun (LawfulElgotMonad.fixpoint f) a
      rw [fixed]
      apply outcome_bind_monotone_proof le_rfl
      rintro (b|next)
      · exact le_rfl
      · exact ih next
  · intro upper bound
    rintro ⟨r,w⟩ observed
    obtain ⟨n, finite⟩ := runs_in_approx (ExceptT.body f) ((mem_iter f a r w).1 observed)
    have below : bottomApprox f n a ≤ upper := bound ⟨n,rfl⟩
    exact below ((approx_outcomes f n a).symm ▸ finite)

end Silmaril.Semantics.NondeterministicTrace.Tagged
