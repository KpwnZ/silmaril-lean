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
  (carryExit orderedRow packedReadbackRep entry_route)

variable {K : Nat} {E : Exits}

local notation "Instr" => signature.Instr

private def atDepth (f : Nat → Leaf K E → Region Instr) (n : Nat) : Tree K E → Region Instr
  | .leaf b => f n b
  | .ask l a b => .case (.op (.ask l) (.var 0)) (atDepth f (n+1) a) (atDepth f (n+1) b)

theorem leafCases {p : Leaf K E → Prop} (jump : ∀ i, p (Leaf.localTarget i E))
    (exit : ∀ x, p (Leaf.outwardTarget E x)) (b : Leaf K E) : p b := by
  cases E <;> cases b
  · exact exit ()
  · exact jump _
  · exact jump _
  · exact exit _

theorem arg_rename (x : E.Index) (ρ : Nat → Nat) (h : ρ 0 = 0) :
    (E.arg x).rename ρ = E.arg x := by
  cases E
  · exact congrArg Tm.var h
  · exact packedExitArg_rename_var0 _ _ h

theorem arg_subst (x : E.Index) (θ : Nat → Tm Instr) (h : θ 0 = .var 0) :
    (E.arg x).subst θ = E.arg x := by
  cases E
  · exact h
  · exact packedExitArg_subst_var0 _ _ h

theorem arg_value (x : E.Index) {Γ : VCtx (Ty Empty)} :
    Tm.BranchValue (Bit :: Γ) (E.arg x) E.result := by
  cases E
  · exact .var (i := 0) rfl
  · exact OrderedExits.exit_value x

private def payload (b : Leaf K E) : Tm Instr :=
  match E with
  | .single => match b with
    | NLeaf.exit => .inl (.var 0)
    | NLeaf.goto j => .inr (packedExitArg j.val (.var 0))
  | .ordered _ => match b with
    | OrderedExits.Leaf.exit i => .inl (packedExitArg i.val (.var 0))
    | OrderedExits.Leaf.jump j => .inr (packedExitArg j.val (.var 0))

theorem free_jump (j : Fin (K+1)) :
    Leaf.free E (Leaf.localTarget j E) = .br 0 (.inr (packedExitArg j.val (.var 0))) := by cases E <;> rfl

theorem free_exit (x : E.Index) :
    Leaf.free E (Leaf.outwardTarget (K := K) E x) = .br 0 (.inl (E.arg x)) := by cases E <;> rfl

private theorem payload_jump (j : Fin (K+1)) :
    payload (Leaf.localTarget j E) = .inr (packedExitArg j.val (.var 0)) := by cases E <;> rfl

private theorem payload_exit (x : E.Index) :
    payload (Leaf.outwardTarget (K := K) E x) = .inl (E.arg x) := by cases E <;> rfl

private theorem free_payload (b : Leaf K E) : Leaf.free E b = .br 0 (payload b) := by
  cases E <;> cases b <;> rfl

theorem free_rename (t : Tree K E) (ρ : Nat → Nat) (h : ρ 0 = 0) : t.free.renameVars ρ = t.free := by
  induction t generalizing ρ with
  | leaf b =>
    change (Leaf.free E b).renameVars ρ = Leaf.free E b
    refine leafCases (K := K) (E := E) (p := fun b => (Leaf.free E b).renameVars ρ = Leaf.free E b) ?_ ?_ b
    · intro j
      rw [free_jump]
      exact congrArg (fun a => Region.br 0 (.inr a)) (packedExitArg_rename_var0 j.val ρ h)
    · intro x
      rw [free_exit]
      exact congrArg (fun a => Region.br 0 (.inl a)) (arg_rename x ρ h)
  | ask l a b ia ib =>
    change Region.case (.op (.ask l) (.var (ρ 0))) (a.free.renameVars (lift ρ)) (b.free.renameVars (lift ρ)) = _
    rw [h, ia (lift ρ) rfl, ib (lift ρ) rfl]
    rfl

theorem free_subst (t : Tree K E) (θ : Nat → Tm Instr) (h : θ 0 = .var 0) : t.free.substVars θ = t.free := by
  induction t generalizing θ with
  | leaf b =>
    change (Leaf.free E b).substVars θ = Leaf.free E b
    refine leafCases (K := K) (E := E) (p := fun b => (Leaf.free E b).substVars θ = Leaf.free E b) ?_ ?_ b
    · intro j
      rw [free_jump]
      exact congrArg (fun a => Region.br 0 (.inr a)) (packedExitArg_subst_var0 j.val θ h)
    · intro x
      rw [free_exit]
      exact congrArg (fun a => Region.br 0 (.inl a)) (arg_subst x θ h)
  | ask l a b ia ib =>
    change Region.case (.op (.ask l) (θ 0)) (a.free.substVars (Tm.liftSubst θ))
      (b.free.substVars (Tm.liftSubst θ)) = _
    rw [h, ia (Tm.liftSubst θ) rfl, ib (Tm.liftSubst θ) rfl]
    rfl

private def pairAt (n : Nat) : Nat → Region Instr := fun _ => .br 0 (.pair (.var (n+2)) (.var 0))

private def paired (n : Nat) (b : Leaf K E) : Region Instr := .br 0 (.pair (.var (n+1)) (payload b))

private theorem free_pair (t : Tree K E) (n : Nat) :
    t.free.lsubst (pairAt n) = atDepth paired n t := by
  induction t generalizing n with
  | leaf b =>
    change (Leaf.free E b).lsubst (pairAt n) = paired n b
    rw [free_payload]
    rfl
  | ask l a b ia ib =>
    change Region.case _ (a.free.lsubst (pairAt (n+1))) (b.free.lsubst (pairAt (n+1))) = _
    rw [ia, ib]
    rfl

private def dropped (n : Nat) (b : Leaf K E) : Region Instr :=
  .let₂ (.pair (.var (n+1)) (payload b))
    (.case (.var 0) (.br 0 (.inl (.var 0))) (.br 0 (.inr (.pair (.var 2) (.var 0)))))

private theorem pair_drop (t : Tree K E) (n : Nat) :
    (atDepth paired n t).lsubst (fun _ => dropCase) = atDepth dropped n t := by
  induction t generalizing n with
  | leaf b => rfl
  | ask l a b ia ib =>
    change Region.case _ ((atDepth paired (n+1) a).lsubst (fun _ => dropCase))
      ((atDepth paired (n+1) b).lsubst (fun _ => dropCase)) = _
    rw [ia, ib]
    rfl

private def routed (n : Nat) (b : Leaf K E) : Region Instr :=
  match E with
  | .single => match b with
    | NLeaf.exit => .br 0 (.inl (.var 0))
    | NLeaf.goto j => .br 0 (.inr (.pair (.var (n+1)) (packedExitArg j.val (.var 0))))
  | .ordered _ => match b with
    | OrderedExits.Leaf.exit i => .br 0 (.inl (packedExitArg i.val (.var 0)))
    | OrderedExits.Leaf.jump j => .br 0 (.inr (.pair (.var (n+1)) (packedExitArg j.val (.var 0))))

private theorem routed_jump (n : Nat) (j : Fin (K+1)) :
    routed n (Leaf.localTarget j E) = .br 0 (.inr (.pair (.var (n+1)) (packedExitArg j.val (.var 0)))) := by
  cases E <;> rfl

private theorem routed_exit (n : Nat) (x : E.Index) :
    routed n (Leaf.outwardTarget (K := K) E x) = .br 0 (.inl (E.arg x)) := by cases E <;> rfl

private theorem packed_jump (j : Fin (K+1)) :
    Leaf.packed E (Leaf.localTarget j E) = .br j.val (.var 0) := by cases E <;> rfl

private theorem packed_exit (x : E.Index) :
    Leaf.packed E (Leaf.outwardTarget (K := K) E x) = .br (K+1) (E.arg x) := by cases E <;> rfl

private theorem lift_carry (c locals : Nat) :
    liftLSubstVars (carryExit (Φ := Instr) c locals) = carryExit (c+1) locals := by
  funext i
  by_cases h : i < locals
  · simp only [liftLSubstVars, carryExit, h, ite_true]
    change Region.br 0 (.inr (.pair (.var (c+2)) ((packedExitArg i (.var 0)).rename (lift Nat.succ)))) = _
    rw [packedExitArg_rename_var0 _ _ rfl]
  · simp [liftLSubstVars, carryExit, h]
    rfl

private theorem block_route (t : Tree K E) (n : Nat) :
    t.packed.lsubst (carryExit (n+1) (K+1)) = atDepth routed n t := by
  induction t generalizing n with
  | leaf b =>
    change (Leaf.packed E b).lsubst (carryExit (n+1) (K+1)) = routed n b
    refine leafCases (K := K) (E := E) (p := fun b => (Leaf.packed E b).lsubst (carryExit (n+1) (K+1)) = routed n b) ?_ ?_ b
    · intro j
      rw [packed_jump, routed_jump, Region.lsubst, carryExit_block (n+1) j]
      change Region.br 0 (.inr (.pair (.var (n+1))
        ((packedExitArg j.val (.var 0)).subst (Tm.singleSubst (.var 0))))) = _
      rw [packedExitArg_subst_var0 j.val (Tm.singleSubst (.var 0)) rfl]
    · intro x
      rw [packed_exit, routed_exit, Region.lsubst, carryExit, ite_eq_right (Nat.lt_irrefl _)]
      rfl
  | ask l a b ia ib =>
    change Region.case _ (a.packed.lsubst (liftLSubstVars (carryExit (n+1) (K+1))))
      (b.packed.lsubst (liftLSubstVars (carryExit (n+1) (K+1)))) = _
    rw [lift_carry, ia, ib]
    rfl

private theorem route_rename (t : Tree K E) (n : Nat) (ρ : Nat → Nat)
    (h : ρ 0 = 0) (j : ρ (n+1) = n+1) :
    (atDepth routed n t).renameVars ρ = atDepth routed n t := by
  induction t generalizing n ρ with
  | leaf b =>
    change (routed n b).renameVars ρ = routed n b
    refine leafCases (K := K) (E := E) (p := fun b => (routed n b).renameVars ρ = routed n b) ?_ ?_ b
    · intro k
      rw [routed_jump]
      change Region.br 0 (.inr (.pair (.var (ρ (n+1))) ((packedExitArg k.val (.var 0)).rename ρ))) = _
      rw [j, packedExitArg_rename_var0 _ _ h]
    · intro x
      rw [routed_exit]
      exact congrArg (fun a => Region.br 0 (.inl a)) (arg_rename x ρ h)
  | ask l a b ia ib =>
    change Region.case (.op (.ask l) (.var (ρ 0))) ((atDepth routed (n+1) a).renameVars (lift ρ))
      ((atDepth routed (n+1) b).renameVars (lift ρ)) = _
    have next : lift ρ (n+1+1) = n+1+1 := congrArg Nat.succ j
    rw [h, ia (n+1) (lift ρ) rfl next, ib (n+1) (lift ρ) rfl next]
    rfl

private theorem drop_route (t : Tree K E) (n : Nat) (Γ : VCtx (Ty Empty))
    (h : At (Bit :: Γ) (n+1) Bit) :
    Paper.Eqv (Bit :: Γ) (atDepth dropped n t) (atDepth routed n t)
      [Silmaril.coprod E.result (Silmaril.product Bit (BitTags K))] := by
  induction t generalizing n Γ with
  | leaf b =>
    change Paper.Eqv _ (dropped n b) (routed n b) _
    refine leafCases (K := K) (E := E) (p := fun b => Paper.Eqv (Bit :: Γ) (dropped n b) (routed n b) [Silmaril.coprod E.result (Silmaril.product Bit (BitTags K))]) ?_ ?_ b
    · intro j
      rw [dropped, payload_jump, routed_jump]
      exact dropCase_jump h (bitTag_value j)
    · intro x
      rw [dropped, payload_exit, routed_exit]
      exact dropCase_return h (arg_value x)
  | ask l a b ia ib =>
    exact .case (A := Bit) (B := Bit) (.op (.var (i := 0) rfl))
      (ia (n+1) (Bit :: Γ) h) (ib (n+1) (Bit :: Γ) h)

theorem row_lift_proof (t : Tree K E) :
    Paper.Eqv [Silmaril.product Bit Bit]
      (seqRegion (whiskerLeftRegion t.free) dropCase)
      (Paper.RetainedLet.unpackBody (t.packed.lsubst (carryExit 1 (K+1))))
      [Silmaril.coprod E.result (Silmaril.product Bit (BitTags K))] := by
  unfold seqRegion whiskerLeftRegion whiskerLeftBody Paper.RetainedLet.unpackBody
  rw [free_rename _ _ rfl, show (fun _ : Nat => Region.br 0 (.pair (.var 2) (.var 0)) : Nat → Region Instr) = pairAt 0 from rfl,
    free_pair, block_route (n := 0), route_rename t 0 (lift (lift Nat.succ)) rfl rfl]
  change Paper.Eqv _ (.let₂ (.var 0) ((atDepth paired 0 t).lsubst (fun _ => dropCase))) _ _
  rw [pair_drop]
  exact .let₂ (A := Bit) (B := Bit) (.var rfl) (drop_route t 0 _ rfl)

theorem free_typed (t : Tree K E) : ValueBranches [Bit] t.free [Silmaril.coprod E.result (BitTags K)] :=
  t.render_typed (fun Γ b => leafCases (K := K) (E := E)
    (p := fun b => ValueBranches (Bit :: Γ) (Leaf.free E b) [Silmaril.coprod E.result (BitTags K)])
    (fun j => by rw [free_jump]; exact .br rfl (.inr (bitTag_value j)))
    (fun x => by rw [free_exit]; exact .br rfl (.inl (arg_value x))) b) []

@[expose] noncomputable def step (t : Table K E) :
    ofType (Φ := Instr) (BitTags K) ⟶ ofType E.result ⨿ ofType (BitTags K) :=
  freeDisp _ (freeOfBlocks (fun i => (t.row i).free) (fun i => free_typed (t.row i)))

private theorem cast_pair {A : Ty Empty} {r s : Region Instr} {L : LCtx (Ty Empty)}
    (h : A = Bit) (eq : Paper.Eqv [Silmaril.product Bit Bit] r s L) :
    Paper.Eqv [Silmaril.product Bit A] r s L := h.symm ▸ eq

private theorem row_cert (t : Table K E) (j : Fin (List.ofFn (fun _ : Fin (K + 1) => Bit)).length) :
    ofRegion (orderedRow (fun _ : Fin (K + 1) => Bit) t.packedBlocks_typed j).property =
      ofRegion (seqValueBranches
        (whiskerLeftRegion_typed Bit ((freeOfBlocks (fun i => (t.row i).free)
          (fun i => free_typed (t.row i))) (atGet _ j)).property)
        (dropCase_typed (X := Bit) (B := E.result) (A := BitTags K))) := by
  apply (Paper.TypeCategory.ofRegion_eq_iff _ _).mpr
  have h := row_lift_proof (t.row ⟨j.val, by simpa using j.isLt⟩)
  exact cast_pair (eq_of_atBit (atGet _ j)) h.symm

private theorem entry_cert (t : Table K E) :
    ofRegion (entry_route (fun _ : Fin (K+1) => Bit) (t.entry_typed (D := [E.result]))) =
      ofRegion (r := .br 0 (.inr (.pair (.var 0) (packedExitArg t.start.val (.var 0)))))
        (.br (L := [Silmaril.coprod E.result (Silmaril.product Bit (BitTags K))]) rfl
          (.inr (.pair (.var (i := 0) rfl) (bitTag_value t.start)))) := by
  apply (Paper.TypeCategory.ofRegion_eq_iff _ _).2
  rw [Table.entry, Region.lsubst, carryExit_block 0 t.start]
  change Paper.Eqv [Bit] (.br 0 (.inr (.pair (.var 0)
    ((packedExitArg t.start.val (.var 0)).subst (Tm.singleSubst (.var 0)))))) _ _
  rw [packedExitArg_subst_var0 t.start.val (Tm.singleSubst (.var 0)) rfl]
  exact .refl (.br rfl (.inr (.pair (.var (i := 0) rfl) (bitTag_value t.start).hasType)))

theorem readback_proof (t : Table K E) :
    ofRegion (packedReadbackRep (fun _ : Fin (K+1) => Bit) t.entry_typed t.packedBlocks_typed).property =
      ofRegion (bitTag_typed t.start) ≫ iterate (step t) :=
  packedReadback_erase _ t.entry_typed t.packedBlocks_typed _ (row_cert t) (bitTag_value t.start)
    (entry_cert t)

theorem tags_succ_type : BitTags (K+1) = Silmaril.coprod Bit (BitTags K) := by
  simp only [BitTags, List.ofFn_succ, packedExitType]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees
