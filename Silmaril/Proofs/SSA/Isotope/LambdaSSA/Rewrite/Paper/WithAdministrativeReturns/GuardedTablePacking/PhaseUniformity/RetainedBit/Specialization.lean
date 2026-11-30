module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithConstructorCaseOperands.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit

open Silmaril.DeBruijn (lift)
open Paper.WithCaseBind.BitQuery (signature constructorBit constructorBit_value)
open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K m : Nat}
local notation "E" => WithGuardedTablePacking.Eqv false
local notation "U" => (Ty.unit : Ty Empty)

private theorem literal_subst (b : Bool) (θ : Nat → Tm Instr) :
    (literal b).subst θ = literal b := by cases b <;> rfl

private theorem transfer_subst (a : OrderedExits.Leaf K m × Bool) (θ : Nat → Tm Instr) :
    (transfer a).substVars θ = transfer a := congrArg (Region.br a.1.index) (literal_subst a.2 θ)

@[expose] def remember (b : Bool) : Nat → Tm Instr :=
  Tm.consSubst (constructorBit b (.var 0)) (fun i => .var (i+2))

/-- Use the native case η rule at the actual newest variable. Each
arm substitutes the constructor carrying its actual bound unit. -/
theorem newest_eta {Γ L : List (Ty Empty)} {r : Region Instr}
    (hr : HasType (Bit :: Γ) r L) :
    E (Bit :: Γ) r (.case (.var 0) (r.substVars (remember false)) (r.substVars (remember true))) L := by
  have hw := hr.renameVars ((Silmaril.Isotope.SSA.Ren.wk Γ Bit).lift Bit)
  have h := SubstitutionEquiv.caseValue (.var (i := 0) (A := Bit) rfl) hw
  have id : Tm.singleSubst (.var 0) ∘ lift Nat.succ = (Tm.var : Nat → Tm Instr) := by
    funext i
    cases i <;> rfl
  have known (b : Bool) : Tm.replaceNewest (constructorBit b (.var 0)) ∘ lift Nat.succ = remember b := by
    funext i
    cases i <;> rfl
  change SubstitutionEquiv (Bit :: Γ)
    (.case (.var 0)
      ((r.renameVars (lift Nat.succ)).substVars (Tm.replaceNewest (constructorBit false (.var 0))))
      ((r.renameVars (lift Nat.succ)).substVars (Tm.replaceNewest (constructorBit true (.var 0)))))
    ((r.renameVars (lift Nat.succ)).substVars (Tm.singleSubst (.var 0))) L at h
  simp only [substVars_renameVars, id, substVars_var, known] at h
  exact .paper (.cfgEta (.native h.symm))

private theorem arm_at (t : Table K m) (i : Fin (K+1)) (tag b : Bool) {Γ : VCtx (Ty Empty)} :
    E (Bit :: U :: Bit :: Γ) ((t.arm i tag).substVars (Tm.liftSubst (remember b)))
      (payloadCase 0 (t.action i b tag)) (Bits (K+1) ++ Bits m) := by
  have rewritten :
      (t.arm i tag).substVars (Tm.liftSubst (remember b)) =
        .case (constructorBit b (.var 1)) (payloadCase 1 (t.action i false tag)) (payloadCase 1 (t.action i true tag)) := by
    simp only [Table.arm, payloadCase, Region.substVars, transfer_subst]
    cases b <;> rfl
  rw [rewritten]
  have h₀ : ValueBranches (U :: Bit :: U :: Bit :: Γ) (payloadCase 1 (t.action i false tag)) _ :=
    payloadCase_typed (index := 1) rfl _
  have h₁ : ValueBranches (U :: Bit :: U :: Bit :: Γ) (payloadCase 1 (t.action i true tag)) _ :=
    payloadCase_typed (index := 1) rfl _
  have reduced (q : Bool) :
      (payloadCase 1 (t.action i q tag)).substVars (Tm.singleSubst (.var 1)) =
        payloadCase 0 (t.action i q tag) := by
    simp only [payloadCase, Region.substVars, transfer_subst]
    rfl
  cases b
  · refine .paper (.cfgEta (.native (.trans (.base (.caseInl (.var (i := 1) rfl) h₀.hasType h₁.hasType)) ?_)))
    simpa only [reduced] using SubstitutionEquiv.letValue (.var (i := 1) rfl) h₀.hasType
  · refine .paper (.cfgEta (.native (.trans (.base (.caseInr (.var (i := 1) rfl) h₀.hasType h₁.hasType)) ?_)))
    simpa only [reduced] using SubstitutionEquiv.letValue (.var (i := 1) rfl) h₁.hasType

theorem query_at (f : Bool → Bool) (b : Bool) {Γ : VCtx (Ty Empty)} :
    WithConstructorCaseOperands.OperandBeta (U :: Γ) ((queryTerm f).subst (remember b)) (literal (f b)) Bit := by
  have shape : (queryTerm f).subst (remember b) =
      .case (constructorBit b (.var 0)) (literal (f false)) (literal (f true)) := by
    simp only [queryTerm, Tm.subst, literal_subst]
    rfl
  rw [shape]
  have h₀ := (literal_value (Γ := U :: U :: Γ) (f false)).hasType
  have h₁ := (literal_value (Γ := U :: U :: Γ) (f true)).hasType
  cases b
  · simpa [constructorBit, literal_subst] using WithConstructorCaseOperands.OperandBeta.left (.var (i := 0) rfl) h₀ h₁
  · simpa [constructorBit, literal_subst] using WithConstructorCaseOperands.OperandBeta.right (.var (i := 0) rfl) h₀ h₁

private theorem block_at (t : Table K m) (i : Fin (K+1)) (b : Bool) {Γ : VCtx (Ty Empty)} :
    E (U :: Bit :: Γ) ((t.block i).substVars (remember b)) (t.residual i b) (Bits (K+1) ++ Bits m) := by
  change E _ (.case (.op (.ask (t.label i)) ((queryTerm (t.query i)).subst (remember b)))
    ((t.arm i false).substVars (Tm.liftSubst (remember b))) ((t.arm i true).substVars (Tm.liftSubst (remember b)))) _ _
  have ha := (query_at (t.query i) b (Γ := Bit :: Γ)).typed.1
  refine (Paper.Extension.Eqv.case (.op ha) (arm_at t i false b) (arm_at t i true b)).trans ?_
  exact ofAdministrativeReturns false (WithAdministrativeReturns.ofConstructorOperands false
    (WithConstructorCaseOperands.Step.caseCall (.ask (t.label i)) (query_at (t.query i) b) rfl
      (payloadCase_typed (index := 0) rfl _) (payloadCase_typed (index := 0) rfl _)).replay)

theorem block_in_context (t : Table K m) (i : Fin (K+1)) {Γ : VCtx (Ty Empty)} :
    E (Bit :: Γ) (t.block i) (t.dispatch i) (Bits (K+1) ++ Bits m) :=
  (newest_eta (.case (.op (.case (.var (i := 0) rfl)
    (literal_value _).hasType (literal_value _).hasType))
      (t.arm_typed i false).hasType (t.arm_typed i true).hasType)).trans
    (.case (.var (i := 0) rfl) (block_at t i false) (block_at t i true))

theorem block_proof (t : Table K m) (i : Fin (K+1)) :
    E [Bit,Bit] (t.block i) (t.dispatch i) (Bits (K+1) ++ Bits m) :=
  block_in_context t i

private theorem entry_proof (i : Fin (K+1)) :
    E [Bit] (.br i.val (.var 0))
      (.case (.var 0) (.br i.val (constructorBit false (.var 0))) (.br i.val (constructorBit true (.var 0)))) (Bits (K+1) ++ Bits m) :=
  newest_eta (.br (at_header i) (.var (i := 0) rfl))

theorem specialize_proof (t : Table K m) (i : Fin (K+1)) :
    E [Bit] (t.enter i) (t.specialized i) (Bits m) :=
  .cfg (fun _ => Bit) (entry_proof i) (block_proof t)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
