module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Defs

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll

open Silmaril.Elgot (iter liftPure LawfulElgotMonad)
open Silmaril.Isotope.LambdaSSA
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Interaction (splitTransfer BlockInput)
open Paper.WithCaseBind.BitQuery (signature Trace queryBit)
open Paper.WithAdministrativeReturns.BitFragment.Recursive (Normal Query)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit answer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

local notation "eval" => Semantics.Erasure.region failure failure raw
local notation "call" => Paper.WithCaseBind.BitQuery.request

private theorem raw_bit (label : Bool) (g : value Bit) :
    raw (.ask label) (encodeBit g) = call label g >>= pure ∘ encodeAnswer := by
  rcases g with v | v <;> cases v <;> rfl

private theorem request_region (label : Bool) (g : value Bit) (env : Env (Sigma Atoms))
    (l r : Region signature.Instr) :
    eval (extend env (encodeBit g)) (.case (.op (.ask label) (.var 0)) l r) =
      (call label g >>= fun
      | .inl x => eval (extend (extend env (encodeBit g)) (encodeBit x)) l
      | .inr x => eval (extend (extend env (encodeBit g)) (encodeBit x)) r) := by
  simp only [Semantics.Erasure.region, Semantics.Erasure.term, extend, pure_bind, raw_bit, bind_assoc]
  apply bind_congr
  intro ans
  change (pure (encodeAnswer ans) >>= _) = _
  rw [pure_bind]
  cases ans <;> rfl

private abbrev State := BlockInput (Sigma Atoms) 1

private def state (g : Bool) : State := (0, encodeBit (bit g))

private noncomputable def step (a : Poll) (env : Env (Sigma Atoms)) (p : State) :
    Trace (Result ⊕ State) :=
  eval (extend env p.2) a.normal.region >>= fun out => pure (splitTransfer 1 out)

private theorem bit_roundtrip (b : value Bit) : bit (queryBit b) = b := by
  rcases b with x | x <;> cases x <;> rfl

private theorem step_agrees (a : Poll) (env : Env (Sigma Atoms)) (g : Bool) :
    step a env (state g) = a.round g >>= pure ∘ Sum.map id state := by
  have returns (right : Bool) (x : value Bit) :
      splitTransfer 1 ((a.exit right).val, encodeBit x) = Sum.inl (a.result right x) := by
    rcases a with ⟨first, repeats, second, swap⟩
    cases right <;> cases swap <;> rfl
  have again (x : value Bit) :
      splitTransfer 1 (0, encodeBit x) = Sum.inr (state (queryBit x)) := by
    rw [state, bit_roundtrip]
    rfl
  have finish (localEnv : Env (Sigma Atoms)) (x : value Bit) :
      (eval (extend localEnv (encodeBit x)) a.finish.region >>= fun out => pure (splitTransfer 1 out)) =
        ((call a.second x >>= pure ∘ a.leaf) >>= pure ∘ Sum.map id state) := by
    simp only [Poll.finish, Normal.region, BitFragment.Recursive.request, Query.term, Fin.val_zero]
    rw [request_region]
    simp only [bind_assoc, Function.comp_apply]
    exact bind_congr fun reply => by
      cases reply <;> simp only [Semantics.Erasure.region, Semantics.Erasure.term, extend, pure_bind,
        returns, Function.comp_apply, Poll.leaf, Sum.map_inl, id_eq]
  rcases a with ⟨first, repeats, second, swap⟩
  cases repeats <;>
    simp only [step, state, Poll.normal, Bool.false_eq_true, ↓reduceIte, Normal.region,
      BitFragment.Recursive.request, Query.term, Fin.val_zero, Poll.round] <;>
    rw [request_region] <;> simp only [bind_assoc] <;>
    apply bind_congr <;> intro reply <;> cases reply
  · simp only [Poll.route, ↓reduceIte, Semantics.Erasure.region, Semantics.Erasure.term,
      extend, pure_bind, again, Function.comp_apply, Sum.map_inr, Poll.onAnswer]
  · simpa only [Poll.onAnswer, Poll.route, Bool.true_eq_false, ↓reduceIte, bind_assoc] using finish _ _
  · simpa only [Poll.onAnswer, Poll.route, Bool.false_eq_true, ↓reduceIte, bind_assoc] using finish _ _
  · simp only [Poll.route, ↓reduceIte, Semantics.Erasure.region, Semantics.Erasure.term,
      extend, pure_bind, again, Function.comp_apply, Sum.map_inr, Poll.onAnswer]

theorem observe_canonical_proof (a : Poll) (g : Bool) :
    observe a.canonical g = iter a.round g := by
  let env := extend (fun _ => .unit) (encodeBit (bit g))
  have exec : observe a.canonical g = iter (step a env) (state g) := by
    unfold observe Poll.canonical cfg
    rw [Semantics.Erasure.region]
    simp only [entry, Semantics.Erasure.region, Semantics.Erasure.term, pure_bind]
    rfl
  have commute : (a.round >=> liftPure (Sum.map id state)) = (liftPure state >=> step a env) := by
    funext b
    simpa only [Bind.kleisliRight, liftPure, Function.comp_apply, pure_bind] using (step_agrees a env b).symm
  rw [exec, ← show iter a.round g = iter (step a env) (state g) by
    simpa only [Bind.kleisliRight, liftPure, Function.comp_apply, pure_bind] using
      congrFun (LawfulElgotMonad.uniformity a.round (step a env) state commute) g]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll
