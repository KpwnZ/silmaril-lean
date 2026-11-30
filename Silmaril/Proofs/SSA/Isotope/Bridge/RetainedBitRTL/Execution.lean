module

public import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Defs
import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Link.Fields.VisibleRuntime.Thms
public import Silmaril.Semantics.ITree.Thms

public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL

open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind)
open Silmaril.SSA.LambdaRTL (CFG Op Val upd)
open Silmaril.SSA.LambdaRTL.CFG (Block Body Term)
open Silmaril.SSA.LambdaRTL.CFG
open Silmaril.SSA.LambdaRTL.CFG.Cyclic.Link.Fields.VisibleRuntime (iter_simulate)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles (Table)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees (Program Transfer emptyHistory push)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit answer)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll
  (Runtime Result encodeBit encodeAnswer)
open Silmaril.Isotope.LambdaSSA (Tm Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend extend_zero extend_succ)
open Silmaril.Isotope.LambdaSSA.Semantics.Interaction (region term)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseBind.BitQuery (constructorBit queryBit)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
  (payloadCase transfer literal queryTerm)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits (Leaf)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll (Atoms)
open Silmaril.Isotope.LambdaSSA.Semantics.Interaction (BlockInput splitTransfer)

namespace Proofs

variable {K m : Nat}

private theorem lookup_local [BEq (Label K m)] [LawfulBEq (Label K m)]
    (rows : Fin (K+1) → Block Unit (Label K m) Bool)
    (i : Fin (K+1)) (keys : List (Fin (K+1))) (mem : i ∈ keys) :
    (keys.map fun j => (Sum.inl j, rows j)).lookup (.inl i : Label K m) = some (rows i) := by
  induction keys with
  | nil => simp at mem
  | cons j js ih =>
    by_cases eq : i = j
    · subst j
      simp
    · have neq : (Sum.inl i : Label K m) ≠ .inl j := fun same => eq (Sum.inl.inj same)
      simp only [List.map_cons, List.lookup_cons, beq_false_of_ne neq]
      exact ih ((List.mem_cons.mp mem).resolve_left eq)

private theorem lookup_exit [BEq (Label K m)] [LawfulBEq (Label K m)]
    (rows : Fin (K+1) → Block Unit (Label K m) Bool)
    (e : Fin m) (keys : List (Fin (K+1))) :
    (keys.map fun j => (Sum.inl j, rows j)).lookup (.inr e : Label K m) = none := by
  apply List.lookup_eq_none_iff.mpr
  rintro item member
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
  simp

theorem admit_sound {g : Graph K m} {t : TableRTL K m} (h : admit? g = some t) :
    t.written = g := by
  unfold admit? at h
  split at h
  · dsimp only at h
    split at h
    · have eq := Option.some.inj h
      exact eq ▸ ‹_ = g›
    · contradiction
  · contradiction

theorem admit_written (t : TableRTL K m) : admit? t.written = some t := by
  have row (i : Fin (K+1)) :
      ((t.written.blocks.lookup (.inl i)).bind fun b => Row.read b.body).getD (.jump (.inl i)) =
        t.row i := by
    rw [TableRTL.written, lookup_local _ _ _ (List.mem_finRange _)]
    cases t.row i <;> rfl
  have decoded : (fun i => ((t.written.blocks.lookup (.inl i)).bind fun b =>
      Row.read b.body).getD (.jump (.inl i))) = t.row := funext row
  unfold admit?
  change (if (TableRTL.mk t.start _).written = t.written then _ else _) = _
  rw [decoded]
  cases t
  simp

private abbrev State (K m : Nat) := Label K m × Bool

private def step (t : TableRTL K m) : State K m → Tree Events ((Fin m × Bool) ⊕ State K m)
  | (.inr e,b) => pure (.inl (e,b))
  | (.inl i,b) => match t.row i with
    | .jump j => pure (.inr (j,b))
    | .ask op l r => vis (.ask (op,b)) fun reply =>
        pure (.inr (if reply.1 then r else l, reply.2))

private def encode (b : Bool) : Runtime := encodeBit (bit b)

private def rtlState (s : State K m) : Cyclic.Transfer Unit (Label K m) Runtime :=
  (s.1, encode s.2, fun _ => encode s.2)

private def ssaState (s : State K m) : BlockInput (Sigma Atoms) (K+m+1) :=
  (position s.1, encode s.2)

private def result (r : Fin m × Bool) : Result := (r.1.val, encode r.2)

private theorem raw_request (op b : Bool) :
    interpretation.raw (.ask op) (encode b) =
      vis (.ask (op,b)) (fun p => pure (encodeAnswer (answer p.1 p.2))) := by
  calc
    _ = interpretation.request op (bit b) >>= pure ∘ encodeAnswer :=
      interpretation.compatible op b
    _ = _ := by
      change request op (bit b) >>= _ = _
      cases b <;> simp [request, queryBit, bit]

private theorem encode_false : encode false = .inl .unit := rfl
private theorem encode_true : encode true = .inr .unit := rfl

private theorem upd_register (store : Unit → Runtime) (value : Runtime) :
    upd store () value = fun _ => value := by
  funext register
  cases register
  simp [upd]

private theorem rtl_step (t : TableRTL K m) (s : State K m) :
    (step t s >>= fun out => pure (out.map (rtlState ∘ fun (r : Fin m × Bool) => (.inr r.1,r.2))
      rtlState)) = Cyclic.step model t.written.blocks (rtlState s) := by
  let : BEq (Label K m) := instBEqOfDecidableEq
  obtain ⟨label,b⟩ := s
  cases label with
  | inr e =>
    simp only [Cyclic.step, rtlState, TableRTL.written, step, pure_bind]
    rw [lookup_exit]
    rfl
  | inl i =>
    simp only [Cyclic.step, rtlState, TableRTL.written]
    rw [lookup_local _ _ _ (List.mem_finRange _)]
    cases row : t.row i with
    | jump j =>
      simp [step, row, Row.body, Body.exec, Term.exec, Val.eval, upd_register, rtlState]
    | ask op l r =>
      simp only [step, row, Row.body, Body.exec, Term.exec, Op.eval, Val.eval, upd_register,
        model, raw_request, vis_bind, pure_bind]
      congr 1
      funext reply
      rcases reply with ⟨tag, payload⟩
      cases tag <;> cases payload <;>
        simp [encodeAnswer, answer, bit, Semantics.encodeValue, encode_false, encode_true, rtlState]

private theorem run_rtl (t : TableRTL K m) (b : Bool) :
    run t.written b = (iter (step t) (.inl t.start,b) >>= fun r => pure (result r)) := by
  let exitState (r : Fin m × Bool) : Cyclic.Transfer Unit (Label K m) Runtime :=
    rtlState (.inr r.1,r.2)
  have sim := iter_simulate (step t) (Cyclic.step model t.written.blocks) rtlState exitState
    (rtl_step t) (.inl t.start,b)
  unfold run Cyclic.run
  simp only [TableRTL.written, Row.body, Body.exec, Term.exec, Val.eval]
  change (iter (Cyclic.step model t.written.blocks) (rtlState (.inl t.start,b)) >>= _) = _
  rw [← sim, bind_assoc]
  simp only [pure_bind, exitState, rtlState]
  rfl

private abbrev EncodedEnv := Env (Sigma Atoms)

private noncomputable def ssaStep (t : TableRTL K m) (env : EncodedEnv) (p : BlockInput (Sigma Atoms) (K+m+1)) :=
  region interpretation.raw (extend env p.2) (t.lower.block p.1) >>= fun out =>
    pure (splitTransfer (K+m+1) out)

private theorem split_local (j : Fin (K+m+1)) (value : Runtime) :
    splitTransfer (K+m+1) (j.val,value) = .inr (j,value) := by
  simp [splitTransfer, j.isLt]

private theorem split_out (e : Fin m) (value : Runtime) :
    splitTransfer (K+m+1) (K+m+1 + e.val,value) = .inl (e.val,value) := by
  simp [splitTransfer, Nat.not_lt_of_ge (Nat.le_add_right _ _)]

private theorem ssa_step (t : TableRTL K m) (env : EncodedEnv) (s : State K m) :
    (step t s >>= fun out => pure (out.map result ssaState)) = ssaStep t env (ssaState s) := by
  obtain ⟨label,b⟩ := s
  cases label with
  | inr e =>
    cases b <;>
      simp [ssaStep, ssaState, Table.block, TableRTL.lower, Program.written, push,
        step, result, encode_false, encode_true, payloadCase, transfer, Transfer.action,
        Leaf.index, literal, constructorBit, region, term, pure_bind, split_out]
  | inl i =>
    cases row : t.row i with
    | jump j =>
      cases b <;>
        simp [ssaStep, ssaState, Table.block, TableRTL.lower, row, Row.lower, Program.written, push,
          step, encode_false, encode_true, payloadCase, transfer, Transfer.action,
          Leaf.index, literal, constructorBit, region, term, pure_bind, split_local]
    | ask op l r =>
      have body : t.lower.block (position (.inl i)) =
          ((Row.ask op l r).lower).written emptyHistory := by
        simp [Table.block, TableRTL.lower, row]
      simp only [ssaStep, ssaState, body, Row.lower, Program.written, region, term,
        pure_bind, step, row, push, Fin.cases_zero, bind_assoc]
      have query :
          term interpretation.raw (extend env (encode b)) (queryTerm fun x => x) = pure (encode b) := by
        cases b <;>
          simp [queryTerm, literal, constructorBit, encode_false, encode_true, term]
      rw [query, pure_bind, raw_request]
      simp only [vis_bind]
      congr 1
      funext reply
      rcases reply with ⟨tag, payload⟩
      cases tag <;> cases payload <;> cases b <;>
        simp [encodeAnswer, answer, bit, Semantics.encodeValue, encode_false, encode_true,
          payloadCase, transfer, Transfer.action, Leaf.index, literal, constructorBit,
          region, term, split_local, Tm.rename, Region.renameVars, ssaState]

private theorem run_ssa (t : TableRTL K m) (b : Bool) :
    Source.runAt t.lower t.lower.start b =
      (iter (step t) (.inl t.start,b) >>= fun r => pure (result r)) := by
  let env : EncodedEnv := extend (fun _ => .unit) (encode b)
  have sim := iter_simulate (step t) (ssaStep t env) ssaState result
    (ssa_step t env) (.inl t.start,b)
  rw [Source.runAt, runLiteral, Table.enter, region]
  simp only [region, term, extend_zero, pure_bind]
  rw [split_local]
  exact sim.symm

theorem square (t : TableRTL K m) (b : Bool) :
    run t.written b = Source.runAt t.lower t.lower.start b :=
  (run_rtl t b).trans (run_ssa t b).symm

end Proofs

end Silmaril.Isotope.Bridge.RetainedBitRTL
