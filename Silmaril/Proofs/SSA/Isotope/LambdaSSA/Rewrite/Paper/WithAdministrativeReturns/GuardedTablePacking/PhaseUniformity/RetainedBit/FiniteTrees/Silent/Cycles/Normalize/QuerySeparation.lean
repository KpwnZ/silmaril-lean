module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.OrderedReflection.PrefixModel
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Execution
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

open Silmaril.Elgot (iter LawfulElgotMonad)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Paper.WithCaseBind.BitQuery (Trace queryBit signature)
open TwoExitPoll (Atoms Result encodeBit encodeAnswer failure)
open RetainedBit (RuntimeEnv RuntimeState inputEnv)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Erasure (Primitive)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

variable {K L N M m : Nat} {A B : Type}

private def report (b : Bool) : Trace A :=
  Tagged.ofOutcomes {(.error b,1)}

private theorem report_bind (b : Bool) (k : A → Trace B) :
    report b >>= k = report b := by
  apply Tagged.outcomes_injective
  ext ⟨r,w⟩
  rw [Tagged.mem_bind]
  cases b <;> simp [report]

private def queryEval (f : signature.Instr) : value (instrSrc f) → Trace (value (instrTrg f)) :=
  match f with
  | .ask _ => report ∘ queryBit

private def queryRaw : Primitive Trace signature.Instr (Sigma Atoms)
  | .ask _, .inl .unit => report false
  | .ask _, .inr .unit => report true
  | _, _ => failure

private theorem query_compatible (f : signature.Instr) (x : value (instrSrc f)) :
    queryRaw f (Isotope.Semantics.encodeValue Atoms _ x) =
      (queryEval f x >>= fun y => pure (Isotope.Semantics.encodeValue Atoms _ y)) := by
  cases f
  rcases x with x | x <;> cases x <;> exact (report_bind _ _).symm

local notation "eval" => Semantics.Erasure.region failure failure queryRaw
local notation "route" => Semantics.Interaction.splitTransfer

private noncomputable def step (rows : Fin (N+1) → Plan N m) (env : RuntimeEnv)
    (s : RuntimeState (N+1)) : Trace (Result ⊕ RuntimeState (N+1)) :=
  eval (extend env s.2) (unitBlock (rows s.1)) >>= pure ∘ route (N+1)

private theorem request_reports (env : RuntimeEnv) (op q : Bool) (a b c d : Plan N m) :
    eval env (unitBlock (.ask op q a b c d)) = report q := by
  have literal_value : Semantics.Erasure.term failure queryRaw env (literal q) = pure (encodeBit (bit q)) := by
    cases q <;>
      simp [literal, Paper.WithCaseBind.BitQuery.constructorBit, Semantics.Erasure.term, bit, encodeBit,
        Semantics.encodeValue]
  have head : queryRaw (.ask op) (encodeBit (bit q)) = report q := by cases q <;> rfl
  rw [unitBlock, Semantics.Erasure.region]
  simp only [Semantics.Erasure.term, literal_value, pure_bind, head, report_bind]

private theorem selected_reports (rows : Fin (N+1) → Plan N m) (entry : Bool → Fin (N+1)) (b : Bool)
    {op q : Bool} {a c d e : Plan N m} (ask : rows (entry b) = .ask op q a c d e) :
    eval (inputEnv b) (unitCFG rows entry) = report q := by
  unfold unitCFG residualEntry
  rw [Semantics.Erasure.region]
  have choose :
      eval (inputEnv b) (.case (.var 0) (.br (entry false).val .unit) (.br (entry true).val .unit)) =
        pure ((entry b).val, .unit) := by
    cases b <;> simp only [inputEnv, Semantics.Erasure.region, Semantics.Erasure.term, extend, pure_bind] <;> rfl
  rw [choose, pure_bind]
  change Sum.elim pure (iter (step rows (inputEnv b))) (route (N+1) ((entry b).val, .unit)) = _
  rw [show route (N+1) ((entry b).val, .unit) = .inr (entry b, .unit) from by
    simp [Semantics.Interaction.splitTransfer, (entry b).isLt]]
  change iter (step rows (inputEnv b)) (entry b, .unit) = _
  rw [congrFun (LawfulElgotMonad.fixpoint (step rows (inputEnv b))) (entry b, .unit)]
  change ((eval _ (unitBlock (rows (entry b))) >>= _) >>= _) = _
  rw [ask, request_reports, report_bind, report_bind]

theorem different_query_not_valid_proof
    (rows : Fin (N+1) → Plan N m) (left : Bool → Fin (N+1))
    (other : Fin (M+1) → Plan M m) (right : Bool → Fin (M+1)) (b : Bool)
    {op q op' q' : Bool} {a c d e : Plan N m} {a' c' d' e' : Plan M m}
    (ask : rows (left b) = .ask op q a c d e) (ask' : other (right b) = .ask op' q' a' c' d' e')
    (neq : q ≠ q') :
    ¬ Valid (unit_cfg_typed rows left).hasType (unit_cfg_typed other right).hasType := by
  intro valid
  have same := NTable.OrderedReflection.erased_eq_of_valid valid b queryEval queryRaw query_compatible
  change eval (inputEnv b) (unitCFG rows left) = eval (inputEnv b) (unitCFG other right) at same
  rw [selected_reports rows left b ask, selected_reports other right b ask'] at same
  have seen : (Except.error q, 1) ∈ (report q' : Trace Result).outcomes := by
    rw [← same]
    exact Set.mem_singleton _
  have eq : q = q' := by simpa [report] using seen
  exact neq eq

theorem different_query_closed_proof {t : Table K m} {u : Table L m}
    (c : Closed t) (d : Closed u) (i : Fin (K+1)) (j : Fin (L+1)) (b : Bool)
    {op q op' q' : Bool} {ff ft tf tt : Plan (count K) m} {ff' ft' tf' tt' : Plan (count L) m}
    (ask : c.row (c.index (i,b)) = .ask op q ff ft tf tt)
    (ask' : d.row (d.index (j,b)) = .ask op' q' ff' ft' tf' tt') (neq : q ≠ q') :
    ¬ Valid (t.enter_typed i).hasType (u.enter_typed j).hasType := by
  intro h
  apply different_query_not_valid_proof c.row (fun v => c.index (i,v))
    d.row (fun v => d.index (j,v)) b ask ask' neq
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ shared
  exact (c.collapse_valid i J M shared).symm.trans ((h J M shared).trans (d.collapse_valid j J M shared))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
