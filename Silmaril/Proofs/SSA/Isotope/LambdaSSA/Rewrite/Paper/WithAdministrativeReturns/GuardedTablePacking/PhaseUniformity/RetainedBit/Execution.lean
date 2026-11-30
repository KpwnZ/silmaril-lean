module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.BitQuery.Execution.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.BitLoop.Prefix.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit

open Silmaril.Elgot (iter Iterate LawfulElgotMonad liftPure)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Paper.WithCaseBind.BitQuery (Trace queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open NTable.OrderedReflection (prefixObserve observeWith rawWith)
open TwoExitPoll (Atoms Result failure encodeBit encodeAnswer)
open BitLoop.Prefix (prefixRequest)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Erasure (Primitive region term)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Interaction (BlockInput)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit answer Answer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

variable {K m : Nat}

abbrev RuntimeState (n : Nat) := BlockInput (Sigma Atoms) n
abbrev RuntimeEnv := Env (Sigma Atoms)

private def carry (s : State K) : RuntimeState (K+1) := (s.1, encodeBit (bit s.2))
private def dense (s : State K) : RuntimeState (count K) := (residualIndex s, .unit)

local notation "eval" => Semantics.Erasure.region failure failure (rawWith true)
local notation "route" => Semantics.Interaction.splitTransfer

@[expose] noncomputable def runtimeStep {n : Nat} (rows : Fin n → Region Instr)
    (env : RuntimeEnv) (s : RuntimeState n) : Trace (Result ⊕ RuntimeState n) :=
  eval (extend env s.2) (rows s.1) >>= pure ∘ route n

section

variable {M : Type → Type _} [Monad M] [LawfulMonad M] [Iterate M]

theorem at_input_with (raw : Primitive M Instr (Sigma Atoms))
    (badTerm : M (Value (Sigma Atoms))) (badRegion : M Result)
    (env : RuntimeEnv) (q : Bool) (l r : Region Instr) :
    region badTerm badRegion raw (extend env (encodeBit (bit q))) (.case (.var 0) l r) =
      region badTerm badRegion raw (extend (extend env (encodeBit (bit q))) .unit) (if q then r else l) := by
  cases q <;> simp only [Semantics.Erasure.region, Semantics.Erasure.term, extend, pure_bind] <;> rfl

theorem at_request_with (raw : Primitive M Instr (Sigma Atoms))
    (badTerm : M (Value (Sigma Atoms))) (badRegion : M Result)
    (env : RuntimeEnv) (label q : Bool) (arms : Bool → Bool → Region Instr)
    (request : M (value Answer))
    (compatible : raw (.ask label) (encodeBit (bit q)) = request >>= pure ∘ encodeAnswer) :
    region badTerm badRegion raw env (.case (.op (.ask label) (literal q))
      (.case (.var 0) (arms false false) (arms false true))
      (.case (.var 0) (arms true false) (arms true true))) =
      request >>= fun
        | .inl p => region badTerm badRegion raw (extend (extend env (encodeBit p)) .unit) (arms false (queryBit p))
        | .inr p => region badTerm badRegion raw (extend (extend env (encodeBit p)) .unit) (arms true (queryBit p)) := by
  have literal_eval : term badTerm raw env (literal q) = pure (encodeBit (bit q)) := by
    cases q <;>
      simp [literal, Paper.WithCaseBind.BitQuery.constructorBit, Semantics.Erasure.term, bit, encodeBit,
        Semantics.encodeValue]
  simp only [Semantics.Erasure.region, Semantics.Erasure.term, literal_eval, pure_bind, compatible, bind_assoc]
  apply bind_congr
  intro reply
  simp only [Function.comp_apply, pure_bind]
  rcases reply with (p | p) <;> rcases p with (p | p) <;> cases p <;> rfl

end

theorem at_input (env : RuntimeEnv) (q : Bool) (l r : Region Instr) :
    eval (extend env (encodeBit (bit q))) (.case (.var 0) l r) =
      eval (extend (extend env (encodeBit (bit q))) .unit) (if q then r else l) :=
  at_input_with (rawWith true) failure failure env q l r

theorem at_request (env : RuntimeEnv) (label q : Bool) (arms : Bool → Bool → Region Instr) :
    eval env (.case (.op (.ask label) (literal q))
      (.case (.var 0) (arms false false) (arms false true))
      (.case (.var 0) (arms true false) (arms true true))) =
      prefixRequest label (bit q) >>= fun
        | .inl p => eval (extend (extend env (encodeBit p)) .unit) (arms false (queryBit p))
        | .inr p => eval (extend (extend env (encodeBit p)) .unit) (arms true (queryBit p)) :=
  at_request_with (rawWith true) failure failure env label q arms (prefixRequest label (bit q)) (by cases q <;> rfl)

private theorem transfer_run (env : RuntimeEnv) (a : OrderedExits.Leaf K m × Bool) :
    (eval env (transfer a) >>= pure ∘ route (K+1)) =
      pure (Sum.map id carry (follow a)) := by
  obtain ⟨dest,b⟩ := a
  cases dest <;> cases b <;> simp [transfer, OrderedExits.Leaf.index, follow,
    Semantics.Erasure.region, Semantics.Erasure.term, literal, Paper.WithCaseBind.BitQuery.constructorBit,
    carry, Semantics.Interaction.splitTransfer, encodeBit, bit, Semantics.encodeValue,
    show ∀ e : Nat, ¬ K+1+e < K+1 by omega]

private theorem split_transfer_run (env : RuntimeEnv) (a : OrderedExits.Leaf K m × Bool) :
    (eval env (splitTransfer a) >>= pure ∘ route (count K)) =
      pure (Sum.map id dense (follow a)) := by
  obtain ⟨dest,b⟩ := a
  cases dest <;> cases b <;> simp [splitTransfer, follow, Semantics.Erasure.region, Semantics.Erasure.term,
    literal, Paper.WithCaseBind.BitQuery.constructorBit, dense, Semantics.Interaction.splitTransfer, encodeBit, bit, Semantics.encodeValue,
    show ∀ e : Nat, ¬ count K+e < count K by omega]

private theorem step_grouped (t : Table K m) (env : RuntimeEnv) (s : State K) :
    runtimeStep t.dispatch env (carry s) = t.step s >>= pure ∘ Sum.map id carry := by
  rw [runtimeStep]
  change (eval (extend env (encodeBit (bit s.2))) (.case (.var 0)
    (t.residual s.1 false) (t.residual s.1 true)) >>= pure ∘ route (K+1)) = _
  rw [at_input, show (if s.2 then t.residual s.1 true else t.residual s.1 false) = t.residual s.1 s.2 by cases s.2 <;> rfl]
  unfold Table.residual payloadCase Table.step
  rw [at_request _ _ _ (fun tag pl => transfer (t.action s.1 s.2 tag pl)), bind_assoc, bind_assoc]
  apply bind_congr
  intro reply
  rcases reply with p | p
  · simpa only [pure_bind, Function.comp_apply] using transfer_run _ (t.action s.1 s.2 false (queryBit p))
  · simpa only [pure_bind, Function.comp_apply] using transfer_run _ (t.action s.1 s.2 true (queryBit p))

private theorem step_split (t : Table K m) (env : RuntimeEnv) (s : State K) :
    runtimeStep (fun j => t.splitBlock (residualState j)) env (dense s) = t.step s >>= pure ∘ Sum.map id dense := by
  simp only [runtimeStep, dense, residualState_index]
  unfold Table.splitBlock Table.step
  rw [at_request _ _ _ (fun tag pl => splitTransfer (t.action s.1 s.2 tag pl)), bind_assoc, bind_assoc]
  apply bind_congr
  intro reply
  rcases reply with p | p
  · simpa only [pure_bind, Function.comp_apply] using split_transfer_run _ (t.action s.1 s.2 false (queryBit p))
  · simpa only [pure_bind, Function.comp_apply] using split_transfer_run _ (t.action s.1 s.2 true (queryBit p))

theorem iter_runtime {n : Nat} {S : Type} (step : S → Trace (Result ⊕ S)) (f : S → RuntimeState n)
    (rows : Fin n → Region Instr) (env : RuntimeEnv)
    (h : ∀ s, runtimeStep rows env (f s) = step s >>= pure ∘ Sum.map id f) (s : S) :
    iter (runtimeStep rows env) (f s) = iter step s := by
  have comm : (step >=> liftPure (Sum.map id f)) = (liftPure f >=> runtimeStep rows env) := by
    funext p
    simpa [liftPure, Bind.kleisliRight] using (h p).symm
  simpa [liftPure, Bind.kleisliRight] using (congrFun (LawfulElgotMonad.uniformity step (runtimeStep rows env) f comm) s).symm

@[expose] def inputEnv (q : Bool) : RuntimeEnv := extend (fun _ => .unit) (encodeBit (bit q))

theorem grouped_prefix_proof (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    prefixObserve (t.specialized i) q = iter t.step (i,q) := by
  unfold prefixObserve observeWith Table.specialized
  rw [Semantics.Erasure.region, at_input]
  have init : eval (extend (inputEnv q) .unit)
      (if q then Region.br i.val (Paper.WithCaseBind.BitQuery.constructorBit true (.var 0))
        else Region.br i.val (Paper.WithCaseBind.BitQuery.constructorBit false (.var 0))) =
      pure (i.val, (carry (i,q)).2) := by
    cases q <;> simp [Semantics.Erasure.region, Semantics.Erasure.term, extend,
      Paper.WithCaseBind.BitQuery.constructorBit, carry, encodeBit, bit, Semantics.encodeValue]
  rw [show extend (fun _ : Nat => (.unit : Silmaril.Isotope.Value (Sigma Atoms))) (encodeBit (bit q)) = inputEnv q by rfl,
    init, pure_bind]
  rw [show route (K+1) (i.val, (carry (i,q)).2) = .inr (carry (i,q)) by simp [Semantics.Interaction.splitTransfer, i.isLt, carry]]
  exact iter_runtime t.step carry t.dispatch (inputEnv q) (step_grouped t _) (i,q)

theorem split_prefix_proof (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    prefixObserve (t.split i) q = iter t.step (i,q) := by
  unfold prefixObserve observeWith Table.split
  rw [Semantics.Erasure.region, at_input]
  have init : eval (extend (inputEnv q) .unit)
      (if q then Region.br (residualIndex (i,true)).val .unit else Region.br (residualIndex (i,false)).val .unit) =
      pure ((residualIndex (i,q)).val, (dense (i,q)).2) := by
    cases q <;> simp [Semantics.Erasure.region, Semantics.Erasure.term, dense]
  rw [show extend (fun _ : Nat => (.unit : Silmaril.Isotope.Value (Sigma Atoms))) (encodeBit (bit q)) = inputEnv q by rfl,
    init, pure_bind]
  rw [show route (count K) ((residualIndex (i,q)).val, (dense (i,q)).2) = .inr (dense (i,q)) by
      simp [Semantics.Interaction.splitTransfer, (residualIndex (i,q)).isLt, dense]]
  exact iter_runtime t.step dense _ (inputEnv q) (step_split t _) (i,q)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
