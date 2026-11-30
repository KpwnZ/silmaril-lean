module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.RequestTrees.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees

open Silmaril.DeBruijn (lift)
open CategoryTheory CategoryTheory.Limits
open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open _root_.Silmaril.Isotope.LambdaSSA.Region.CfgEta.TypeCategory
  (seqValueBranches whiskerLeftRegion whiskerLeftBody whiskerLeftRegion_typed)
open _root_.Silmaril.Isotope.LambdaSSA.Region.Paper.TypeCategory (ofType ofRegion iterate)
open _root_.Silmaril.Isotope.LambdaSSA.Region.Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback
  (carryExit orderedRow packedReadbackRep)

variable {K : Nat}

local notation "Instr" => signature.Instr

private def atDepth (f : Nat → NLeaf K → Region Instr) (n : Nat) : Tree K → Region Instr
  | .leaf b => f n b
  | .ask l a b => .case (.op (.ask l) (.var 0)) (atDepth f (n+1) a) (atDepth f (n+1) b)

private def payload : NLeaf K → Tm Instr
  | .exit => .inl (.var 0)
  | .goto j => .inr (packedExitArg j.val (.var 0))

private theorem payload_rename (b : NLeaf K) (ρ : Nat → Nat) (h : ρ 0 = 0) :
    (payload b).rename ρ = payload b := by
  cases b with
  | exit => exact congrArg (fun i => Tm.inl (Tm.var i)) h
  | goto j => exact congrArg Tm.inr (packedExitArg_rename_var0 j.val ρ h)

theorem free_rename (t : Tree K) (ρ : Nat → Nat) (h : ρ 0 = 0) : t.free.renameVars ρ = t.free := by
  induction t generalizing ρ with
  | leaf b =>
    have shape : (Tree.leaf b).free = .br 0 (payload b) := by cases b <;> rfl
    rw [shape]
    exact congrArg (Region.br 0) (payload_rename b ρ h)
  | ask l a b ia ib =>
    change Region.case (.op (.ask l) (.var (ρ 0))) (a.free.renameVars (lift ρ)) (b.free.renameVars (lift ρ)) = _
    rw [h, ia (lift ρ) rfl, ib (lift ρ) rfl]
    rfl

theorem free_subst (t : Tree K) (θ : Nat → Tm Instr) (h : θ 0 = .var 0) : t.free.substVars θ = t.free := by
  induction t generalizing θ with
  | leaf b =>
    cases b with
    | exit => exact congrArg (fun a => Region.br 0 (.inl a)) h
    | goto j => exact congrArg (fun a => Region.br 0 (.inr a)) (packedExitArg_subst_var0 j.val θ h)
  | ask l a b ia ib =>
    change Region.case (.op (.ask l) (θ 0)) (a.free.substVars (Tm.liftSubst θ))
      (b.free.substVars (Tm.liftSubst θ)) = _
    rw [h, ia (Tm.liftSubst θ) rfl, ib (Tm.liftSubst θ) rfl]
    rfl

private def pairAt (n : Nat) : Nat → Region Instr := fun _ => .br 0 (.pair (.var (n+2)) (.var 0))

private def paired (n : Nat) (b : NLeaf K) : Region Instr := .br 0 (.pair (.var (n+1)) (payload b))

private theorem free_pair (t : Tree K) (n : Nat) :
    t.free.lsubst (pairAt n) = atDepth paired n t := by
  induction t generalizing n with
  | leaf b => cases b <;> rfl
  | ask l a b ia ib =>
    change Region.case _ (a.free.lsubst (pairAt (n+1))) (b.free.lsubst (pairAt (n+1))) = _
    rw [ia, ib]
    rfl

private def dropped (n : Nat) (b : NLeaf K) : Region Instr :=
  .let₂ (.pair (.var (n+1)) (payload b))
    (.case (.var 0) (.br 0 (.inl (.var 0))) (.br 0 (.inr (.pair (.var 2) (.var 0)))))

private theorem pair_drop (t : Tree K) (n : Nat) :
    (atDepth paired n t).lsubst (fun _ => dropCase) = atDepth dropped n t := by
  induction t generalizing n with
  | leaf b => rfl
  | ask l a b ia ib =>
    change Region.case _ ((atDepth paired (n+1) a).lsubst (fun _ => dropCase))
      ((atDepth paired (n+1) b).lsubst (fun _ => dropCase)) = _
    rw [ia, ib]
    rfl

private def routed (n : Nat) : NLeaf K → Region Instr
  | .exit => .br 0 (.inl (.var 0))
  | .goto j => .br 0 (.inr (.pair (.var (n+1)) (packedExitArg j.val (.var 0))))

private theorem lift_carry (c locals : Nat) :
    liftLSubstVars (carryExit (Φ := Instr) c locals) = carryExit (c+1) locals := by
  funext i
  by_cases h : i < locals
  · simp only [liftLSubstVars, carryExit, h, ite_true]
    change Region.br 0 (.inr (.pair (.var (c+2)) ((packedExitArg i (.var 0)).rename (lift Nat.succ)))) = _
    rw [packedExitArg_rename_var0 _ _ rfl]
  · simp [liftLSubstVars, carryExit, h]
    rfl

private theorem block_route (t : Tree K) (n : Nat) :
    t.block.lsubst (carryExit (n+1) (K+1)) = atDepth routed n t := by
  induction t generalizing n with
  | leaf b =>
    cases b with
    | exit => simp [Tree.block, Tree.render, NLeaf.idx, NLeaf.fin, carryExit, Region.lsubst]; rfl
    | goto j =>
      simp only [Tree.block, Tree.render, NLeaf.idx, NLeaf.fin, Fin.val_castSucc, Region.lsubst,
        carryExit_block]
      change Region.br 0 (.inr (.pair (.var (n+1))
        ((packedExitArg j.val (.var 0)).subst (Tm.singleSubst (.var 0))))) = _
      rw [packedExitArg_subst_var0 j.val (Tm.singleSubst (.var 0)) rfl]
      rfl
  | ask l a b ia ib =>
    change Region.case _ (a.block.lsubst (liftLSubstVars (carryExit (n+1) (K+1))))
      (b.block.lsubst (liftLSubstVars (carryExit (n+1) (K+1)))) = _
    rw [lift_carry, ia, ib]
    rfl

private theorem route_rename (t : Tree K) (n : Nat) (ρ : Nat → Nat)
    (h : ρ 0 = 0) (j : ρ (n+1) = n+1) :
    (atDepth routed n t).renameVars ρ = atDepth routed n t := by
  induction t generalizing n ρ with
  | leaf b =>
    cases b with
    | exit => exact congrArg (fun m => Region.br 0 (.inl (.var m))) h
    | goto k =>
      change Region.br 0 (.inr (.pair (.var (ρ (n+1))) ((packedExitArg k.val (.var 0)).rename ρ))) =
        Region.br 0 (.inr (.pair (.var (n+1)) (packedExitArg k.val (.var 0))))
      rw [j, packedExitArg_rename_var0 _ _ h]
  | ask l a b ia ib =>
    change Region.case (.op (.ask l) (.var (ρ 0))) ((atDepth routed (n+1) a).renameVars (lift ρ))
      ((atDepth routed (n+1) b).renameVars (lift ρ)) = _
    have next : lift ρ (n+1+1) = n+1+1 := congrArg Nat.succ j
    rw [h, ia (n+1) (lift ρ) rfl next, ib (n+1) (lift ρ) rfl next]
    rfl

private theorem drop_route (t : Tree K) (n : Nat) (Γ : VCtx (Ty Empty))
    (h : At (Bit :: Γ) (n+1) Bit) :
    Paper.Eqv (Bit :: Γ) (atDepth dropped n t) (atDepth routed n t)
      [Silmaril.coprod Bit (Silmaril.product Bit (BitTags K))] := by
  induction t generalizing n Γ with
  | leaf b =>
    cases b with
    | exit => exact dropCase_return h (.var (i := 0) rfl)
    | goto j => exact dropCase_jump h (bitTag_value j)
  | ask l a b ia ib =>
    exact .case (A := Bit) (B := Bit) (.op (.var (i := 0) rfl))
      (ia (n+1) (Bit :: Γ) h) (ib (n+1) (Bit :: Γ) h)

theorem row_lift_proof (t : Tree K) :
    Paper.Eqv [Silmaril.product Bit Bit]
      (seqRegion (whiskerLeftRegion t.free) dropCase)
      (Paper.RetainedLet.unpackBody (t.block.lsubst (carryExit 1 (K+1))))
      [Silmaril.coprod Bit (Silmaril.product Bit (BitTags K))] := by
  unfold seqRegion whiskerLeftRegion whiskerLeftBody Paper.RetainedLet.unpackBody
  rw [free_rename _ _ rfl, show (fun _ : Nat => Region.br 0 (.pair (.var 2) (.var 0)) : Nat → Region Instr) = pairAt 0 from rfl,
    free_pair, block_route (n := 0), route_rename t 0 (lift (lift Nat.succ)) rfl rfl]
  change Paper.Eqv _ (.let₂ (.var 0) ((atDepth paired 0 t).lsubst (fun _ => dropCase))) _ _
  rw [pair_drop]
  exact .let₂ (A := Bit) (B := Bit) (.var rfl) (drop_route t 0 _ rfl)

theorem free_typed (t : Tree K) : ValueBranches [Bit] t.free [Silmaril.coprod Bit (BitTags K)] :=
  t.render_typed (fun _ => nleaf_free_typed) []

@[expose] noncomputable def step (t : Table K) :
    ofType (Φ := Instr) (BitTags K) ⟶ ofType Bit ⨿ ofType (BitTags K) :=
  freeDisp _ (freeOfBlocks (fun i => (t.row i).free) (fun i => free_typed (t.row i)))

private theorem cast_pair {A : Ty Empty} {r s : Region Instr} {L : LCtx (Ty Empty)}
    (h : A = Bit) (eq : Paper.Eqv [Silmaril.product Bit Bit] r s L) :
    Paper.Eqv [Silmaril.product Bit A] r s L := h.symm ▸ eq

private theorem row_cert (t : Table K) (j : Fin (List.ofFn (fun _ : Fin (K + 1) => Bit)).length) :
    ofRegion (orderedRow (fun _ : Fin (K + 1) => Bit) t.blocks_typed j).property =
      ofRegion (seqValueBranches
        (whiskerLeftRegion_typed Bit ((freeOfBlocks (fun i => (t.row i).free)
          (fun i => free_typed (t.row i))) (atGet _ j)).property)
        (dropCase_typed (X := Bit) (B := Bit) (A := BitTags K))) := by
  apply (Paper.TypeCategory.ofRegion_eq_iff _ _).mpr
  have h := row_lift_proof (t.row ⟨j.val, by simpa using j.isLt⟩)
  exact cast_pair (eq_of_atBit (atGet _ j)) h.symm

theorem readback_proof (t : Table K) :
    ofRegion (packedReadbackRep (fun _ : Fin (K+1) => Bit) t.entry_typed t.blocks_typed).property =
      ofRegion (bitTag_typed t.start) ≫ iterate (step t) :=
  packedReadback_erase _ t.entry_typed t.blocks_typed _ (row_cert t) (bitTag_value t.start)
    (NTable.entry_tag (⟨t.label, fun _ _ => .exit, t.start⟩ : NTable K))

theorem tags_succ_type : BitTags (K+1) = Silmaril.coprod Bit (BitTags K) := by
  simp only [BitTags, List.ofFn_succ, packedExitType]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees
