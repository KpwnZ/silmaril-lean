module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Typing
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.Specialization
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.SplitReplay.Dispatch
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithConstructorCaseOperands.Thms

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees

open OrderedExits (Bits)
open SplitReplay (U Edge oldEdge newEdge render_constant)
open Paper.WithCaseBind.BitQuery (constructorBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K m : Nat}
local notation "E" => WithGuardedTablePacking.Eqv false
local notation "L" => Bits (K+1) ++ Bits m

def Plan.tree {C : LCtx (Ty Empty)} (edge : Transfer K m → Edge C m) {A : Ty Empty} :
    Plan K m → SplitReplay.Tree C m A
  | .stop a => .leaf (edge a)
  | .ask op q a b c d => .ask op q (.test (a.tree edge) (b.tree edge)) (.test (c.tree edge) (d.tree edge))

def programTree (p : Program K m 0) : SplitReplay.Tree (Bits (K+1)) m Bit :=
  .test ((p.close (push emptyHistory false)).tree (oldEdge ∘ Transfer.action))
    ((p.close (push emptyHistory true)).tree (oldEdge ∘ Transfer.action))

abbrev bitTree (t : Table K m) (i : Fin (K+1)) := programTree (t.program i)

private theorem transfer_subst (a : OrderedExits.Leaf K m × Bool) (θ : Nat → Tm Instr) :
    (transfer a).substVars θ = transfer a :=
  congrArg (Region.br a.1.index) (SplitReplay.literal_subst _ _)

private theorem transfer_written (a : OrderedExits.Leaf K m × Bool) :
    (oldEdge a).written = transfer a := by
  rcases a with ⟨l,b⟩
  cases l <;> simp [oldEdge, Edge.written, transfer, OrderedExits.Leaf.index, SplitReplay.Payload.term, Bits]

private theorem written_frame {n : Nat} (p : Program K m n) (h : History n)
    (θ η : Nat → Tm Instr) (keep : θ 0 = η 0) :
    (p.written h).substVars θ = (p.written h).substVars η := by
  induction p generalizing θ η with
  | stop a => simp [Program.written, payloadCase, Region.substVars, Tm.subst, keep, transfer_subst]
  | ask op query l r hl hr =>
    have same : (Tm.liftSubst (Tm.liftSubst θ) ∘ Nat.succ) 0 =
        (Tm.liftSubst (Tm.liftSubst η) ∘ Nat.succ) 0 := rfl
    simp only [Program.written, queryTerm, Region.substVars, Tm.subst, keep, SplitReplay.literal_subst,
      substVars_renameVars, hl _ _ _ same, hr _ _ _ same]
    change Region.case _ (.case (Tm.liftSubst θ 1) _ _) (.case (Tm.liftSubst θ 1) _ _) =
      Region.case _ (.case (Tm.liftSubst η 1) _ _) (.case (Tm.liftSubst η 1) _ _)
    rw [show Tm.liftSubst θ 1 = Tm.liftSubst η 1 from congrArg (Tm.rename Nat.succ) keep]

private theorem resolve_arm {n : Nat} (p : Program K m (n+1)) (h : History n)
    (b : Bool) {Γ : VCtx (Ty Empty)} :
    E (Bit :: U :: Bit :: Γ)
      ((.case (.var 1) ((p.written (push h false)).renameVars Nat.succ)
        ((p.written (push h true)).renameVars Nat.succ) : Region Instr).substVars (Tm.liftSubst (remember b)))
      (p.written (push h b)) L := by
  have keep (q : Bool) :
      (((p.written (push h q)).renameVars Nat.succ).substVars (Tm.liftSubst (Tm.liftSubst (remember b)))) =
        (p.written (push h q)).renameVars Nat.succ := by
    rw [substVars_renameVars, ← substVars_var ((p.written (push h q)).renameVars Nat.succ), substVars_renameVars]
    exact written_frame p _ _ _ rfl
  simp only [Region.substVars, Tm.subst, keep]
  rw [show Tm.liftSubst (remember b) 1 = constructorBit b (.var 1) by cases b <;> rfl]
  let wt (q : Bool) := (p.written_typed_proof (push h q) (Γ := U :: Bit :: Γ)).renameVars
    (SSA.Ren.wk (Bit :: U :: Bit :: Γ) U)
  have reduce (q : Bool) :
      ((p.written (push h q)).renameVars Nat.succ).substVars (Tm.singleSubst (.var 1)) = p.written (push h q) := by
    rw [substVars_renameVars]
    exact (written_frame p _ _ Tm.var rfl).trans (substVars_var _)
  cases b
  · refine .paper (.cfgEta (.native (.trans (.base (.caseInl (.var (i := 1) rfl) (wt false).hasType (wt true).hasType)) ?_)))
    simpa only [reduce] using SubstitutionEquiv.letValue (.var (i := 1) rfl) (wt false).hasType
  · refine .paper (.cfgEta (.native (.trans (.base (.caseInr (.var (i := 1) rfl) (wt false).hasType (wt true).hasType)) ?_)))
    simpa only [reduce] using SubstitutionEquiv.letValue (.var (i := 1) rfl) (wt true).hasType

private abbrev asBitTree (p : Plan K m) : SplitReplay.Tree (Bits (K+1)) m U :=
  p.tree (oldEdge ∘ Transfer.action)

private abbrev testPlans (p q : Plan K m) : SplitReplay.Tree (Bits (K+1)) m Bit :=
  .test (asBitTree p) (asBitTree q)

private theorem test_written {Γ : VCtx (Ty Empty)} {p q : Plan K m} {r s : Region Instr}
    (l : E (U :: Bit :: Γ) r (asBitTree p).written L)
    (h : E (U :: Bit :: Γ) s (asBitTree q).written L) :
    E (Bit :: Γ) (.case (.var 0) r s) (testPlans p q).written L := by
  simpa only [SplitReplay.Tree.written, SplitReplay.Tree.render, render_constant] using
    (Paper.Extension.Eqv.case (.var (i := 0) rfl) l h)

private theorem specialized {n : Nat} (p : Program K m n) (h : History n) (b : Bool)
    {Γ : VCtx (Ty Empty)} :
    E (U :: Bit :: Γ) ((p.written h).substVars (remember b))
      (asBitTree (p.close (push h b))).written L := by
  induction p generalizing b Γ with
  | stop a =>
    simp only [Program.written, payloadCase, Region.substVars, Tm.subst, transfer_subst, Program.close,
      Plan.tree, SplitReplay.Tree.written, SplitReplay.Tree.render, Function.comp_apply, transfer_written]
    let wt (q : Bool) := transfer_typed (Γ := U :: U :: Bit :: Γ) (a (push h q)).action
    cases b
    · refine .paper (.cfgEta (.native (.trans (.base (.caseInl (.var (i := 0) rfl) (wt false).hasType (wt true).hasType)) ?_)))
      simpa only [transfer_subst] using SubstitutionEquiv.letValue (.var (i := 0) rfl) (wt false).hasType
    · refine .paper (.cfgEta (.native (.trans (.base (.caseInr (.var (i := 0) rfl) (wt false).hasType (wt true).hasType)) ?_)))
      simpa only [transfer_subst] using SubstitutionEquiv.letValue (.var (i := 0) rfl) (wt true).hasType
  | @ask n op query l r hl hr =>
    let leg (p : Program K m (n+1)) : SplitReplay.Tree (Bits (K+1)) m Bit :=
      testPlans (p.close (push (push h b) false)) (p.close (push (push h b) true))
    have lf : E (Bit :: U :: Bit :: Γ) (l.written (push h b)) (leg l).written L :=
      (newest_eta (l.written_typed_proof (push h b)).hasType).trans
        (test_written (hl (push h b) false) (hl (push h b) true))
    have rf : E (Bit :: U :: Bit :: Γ) (r.written (push h b)) (leg r).written L :=
      (newest_eta (r.written_typed_proof (push h b)).hasType).trans
        (test_written (hr (push h b) false) (hr (push h b) true))
    have beta := query_at (fun q => query (push h q)) b (Γ := Bit :: Γ)
    have eq := Paper.Extension.Eqv.case (.op (f := .ask op) beta.typed.1)
      ((resolve_arm l h b).trans lf) ((resolve_arm r h b).trans rf)
    have reduced := WithConstructorCaseOperands.Step.caseCall (.ask op) beta rfl
      (leg l).written_typed (leg r).written_typed
    rw [Program.written, Program.close]
    change E _ _ ((SplitReplay.Tree.ask (A := U) op (query (push h b)) (leg l) (leg r)).written) _
    simpa only [SplitReplay.Tree.written, SplitReplay.Tree.render, render_constant, Region.substVars, Tm.subst] using
      eq.trans (ofAdministrativeReturns false (WithAdministrativeReturns.ofConstructorOperands false reduced.replay))

theorem program_tree_row (p : Program K m 0) :
    E [Bit,Bit] (p.written emptyHistory) (programTree p).written L :=
  (newest_eta (p.written_typed_proof emptyHistory).hasType).trans
    (test_written (specialized p emptyHistory false) (specialized p emptyHistory true))

theorem bit_tree_row (t : Table K m) (i : Fin (K+1)) :
    E [Bit,Bit] (t.block i) (bitTree t i).written L :=
  program_tree_row (t.program i)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees
