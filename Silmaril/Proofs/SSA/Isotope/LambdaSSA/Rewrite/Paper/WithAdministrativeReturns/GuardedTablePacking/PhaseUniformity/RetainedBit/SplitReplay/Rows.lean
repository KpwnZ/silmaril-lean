module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.SplitReplay.Regroup
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.SplitReplay

open Silmaril.DeBruijn (lift)
open Paper.WithCaseBind.BitQuery (constructorBit)
open OrderedExits (Bits)
open CfgEta.TypeCategory (seqValueBranches whiskerLeftRegion_typed whiskerLeftRegion whiskerLeftBody)
open Paper.TypeCategory (ofRegion ofRegion_eq_iff)
open Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback
  (carryExit orderedRow)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {L : LCtx (Ty Empty)} {m K : Nat}
local notation "P" => packedExitType L
local notation "Y" => OrderedExits.ResultTy m

/-- The two kinds of closed payloads used by the literal tables. -/
inductive Payload : Ty Empty → Type where
  | unit : Payload U
  | bit (b : Bool) : Payload Bit

def Payload.term {A : Ty Empty} : Payload A → Tm Instr
  | .unit => .unit
  | .bit b => literal b

theorem Payload.value {A : Ty Empty} (a : Payload A) {Γ : VCtx (Ty Empty)} :
    Tm.BranchValue Γ a.term A := by cases a with
  | unit => exact .unit
  | bit b => exact literal_value b

@[simp] theorem Payload.rename {A : Ty Empty} (a : Payload A) (ρ : Nat → Nat) :
    a.term.rename ρ = a.term := by cases a with
  | unit => rfl
  | bit b => cases b <;> rfl

@[simp] theorem Payload.subst {A : Ty Empty} (a : Payload A) (θ : Nat → Tm Instr) :
    a.term.subst θ = a.term := by cases a with
  | unit => rfl
  | bit b => cases b <;> rfl

@[simp] theorem tag_arg_rename (i : Nat) (a : Tm Instr) (ρ : Nat → Nat) :
    (packedExitArg i a).rename ρ = packedExitArg i (a.rename ρ) := by
  induction i <;> simp [packedExitArg, Tm.rename, *]

@[simp] theorem tag_arg_subst (i : Nat) (a : Tm Instr) (θ : Nat → Tm Instr) :
    (packedExitArg i a).subst θ = packedExitArg i (a.subst θ) := by
  induction i <;> simp [packedExitArg, Tm.subst, *]

theorem tag_value {i : Nat} {A : Ty Empty} {Γ : VCtx (Ty Empty)} {a : Tm Instr}
    (h : At L i A) (ha : Tm.BranchValue Γ a A) :
    Tm.BranchValue Γ (packedExitArg i a) (packedExitType L) := by
  induction L generalizing i with
  | nil => simp [At] at h
  | cons B L ih =>
    cases i with
    | zero =>
      obtain rfl : B = A := Option.some.inj h
      exact .inl ha
    | succ i => exact .inr (ih (show At L i A from h))


inductive Edge (L : LCtx (Ty Empty)) (m : Nat) where
  | out (i : Fin m) (b : Bool)
  | next {i A} (h : At L i A) (a : Payload A)

def Edge.written : Edge L m → Region Instr
  | .out i b => .br (L.length + i.val) (literal b)
  | .next (i := i) _ a => .br i a.term

def Edge.packed : Edge L m → Region Instr
  | .out i b => .br L.length (packedExitArg i.val (literal b))
  | .next (i := i) _ a => .br i a.term

def Edge.free : Edge L m → Tm Instr
  | .out i b => .inl (packedExitArg i.val (literal b))
  | .next (i := i) _ a => .inr (packedExitArg i a.term)

theorem Edge.free_value (a : Edge L m) {Γ : VCtx (Ty Empty)} :
    Tm.BranchValue Γ a.free (Silmaril.coprod Y P) := by
  cases a with
  | out i b => exact .inl (tag_value (SSA.FiniteSum.at_ofFn (fun _ => Bit) i) (literal_value b))
  | next h a => exact .inr (tag_value h a.value)

@[simp] private theorem Edge.rename_free (e : Edge L m) (ρ : Nat → Nat) :
    e.free.rename ρ = e.free := by
  cases e with
  | out i b => cases b <;> simp [Edge.free, literal, constructorBit, Tm.rename]
  | next h a => simp [Edge.free, Tm.rename]

@[simp] private theorem Edge.subst_free (e : Edge L m) (θ : Nat → Tm Instr) :
    e.free.subst θ = e.free := by
  cases e with
  | out i b => cases b <;> simp [Edge.free, literal, constructorBit, Tm.subst]
  | next h a => simp [Edge.free, Tm.subst]

/-- Internal description of the two already written row shapes. -/
inductive Tree (L : LCtx (Ty Empty)) (m : Nat) : Ty Empty → Type where
  | leaf {A} (a : Edge L m) : Tree L m A
  | test (left right : Tree L m U) : Tree L m Bit
  | ask {A} (label query : Bool) (left right : Tree L m Bit) : Tree L m A

def Tree.render (f : Nat → Edge L m → Region Instr) (d : Nat) {A : Ty Empty} : Tree L m A → Region Instr
  | .leaf a => f d a
  | .test l r => .case (.var 0) (l.render f (d+1)) (r.render f (d+1))
  | .ask label q l r => .case (.op (.ask label) (literal q)) (l.render f (d+1)) (r.render f (d+1))

def Tree.written {A : Ty Empty} (t : Tree L m A) : Region Instr := t.render (fun _ => Edge.written) 0
def Tree.packed {A : Ty Empty} (t : Tree L m A) : Region Instr := t.render (fun _ => Edge.packed) 0
def Tree.free {A : Ty Empty} (t : Tree L m A) : Region Instr := t.render (fun _ e => .br 0 e.free) 0

theorem render_constant {X : Ty Empty} {f : Edge L m → Region Instr} (t : Tree L m X)
    (d : Nat) : t.render (fun _ => f) d = t.render (fun _ => f) 0 := by
  induction t generalizing d <;> simp [Tree.render, *]

theorem Tree.free_typed {A : Ty Empty} (t : Tree L m A) {Γ : VCtx (Ty Empty)} (d : Nat := 0) :
    ValueBranches (A :: Γ) (t.render (fun _ e => .br 0 e.free) d) [Silmaril.coprod Y P] := by
  induction t generalizing Γ d with
  | leaf e => exact .br rfl e.free_value
  | test l r hl hr => exact .case (.var (i := 0) rfl) (hl (d+1)) (hr (d+1))
  | ask label q l r hl hr => exact .case (.op (literal_value q).hasType) (hl (d+1)) (hr (d+1))

theorem Edge.written_typed (a : Edge L m) {Γ : VCtx (Ty Empty)} :
    ValueBranches Γ a.written (L ++ Bits m) := by
  cases a with
  | out e b =>
    apply ValueBranches.br _ (literal_value b)
    rw [At, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact SSA.FiniteSum.at_ofFn (fun _ : Fin m => Bit) e
  | next hi a =>
    exact .br ((List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1).trans hi) a.value

theorem Tree.written_typed {A : Ty Empty} (t : Tree L m A) {Γ : VCtx (Ty Empty)} :
    ValueBranches (A :: Γ) t.written (L ++ Bits m) := by
  unfold Tree.written
  induction t generalizing Γ with
  | leaf a => exact a.written_typed
  | test l r hl hr =>
    exact .case (.var (i := 0) rfl) (by simpa only [render_constant] using hl) (by simpa only [render_constant] using hr)
  | ask op q l r hl hr =>
    exact .case (.op (literal_value q).hasType) (by simpa only [render_constant] using hl) (by simpa only [render_constant] using hr)

theorem lift_tag (n : Nat) : liftLSubstVars (tagExits (Φ := Instr) n) = tagExits n := by
  funext i
  rw [liftLSubstVars]
  by_cases hi : i < n
  · rw [tagExits_local hi]
    rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw [tagExits_outward]
    change Region.br n ((packedExitArg j (.var 0)).rename (lift Nat.succ)) = _
    simp only [tag_arg_rename, Tm.rename]
    rfl

theorem Tree.pack_written {A : Ty Empty} (t : Tree L m A) :
    t.written.lsubst (tagExits L.length) = t.packed := by
  induction t with
  | leaf e =>
    cases e with
    | out i b =>
      change (tagExits (Φ := Instr) L.length (L.length+i.val)).substVars (Tm.singleSubst (literal b)) = _
      rw [tagExits_outward]
      simp only [Region.substVars, tag_arg_subst, Tm.subst]
      rfl
    | next h a =>
      rename_i j A
      have lt := (List.getElem?_eq_some_iff.1 h).1
      change (tagExits (Φ := Instr) L.length j).substVars (Tm.singleSubst a.term) = _
      rw [tagExits_local lt]
      rfl
  | test l r hl hr =>
    simpa only [written, packed, render, Region.lsubst, lift_tag, render_constant] using
      congrArg₂ (Region.case (.var 0)) hl hr
  | ask label q l r hl hr =>
    simpa only [written, packed, render, Region.lsubst, lift_tag, render_constant] using
      congrArg₂ (Region.case (.op (.ask label) (literal q))) hl hr

private def paired (d : Nat) (e : Edge L m) : Region Instr :=
  .br 0 (.pair (.var (d+1)) e.free)

private def dropPair (d : Nat) (e : Edge L m) : Region Instr :=
  .let₂ (.pair (.var (d+1)) e.free)
    (.case (.var 0) (.br 0 (.inl (.var 0))) (.br 0 (.inr (.pair (.var 2) (.var 0)))))

private def routed (d : Nat) : Edge L m → Region Instr
  | .out i b => .br 0 (.inl (packedExitArg i.val (literal b)))
  | .next (i := i) _ a => .br 0 (.inr (.pair (.var (d+1)) (packedExitArg i a.term)))

private def pairAt (d : Nat) : Nat → Region Instr := fun _ => .br 0 (.pair (.var (d+2)) (.var 0))

private theorem free_pair {A : Ty Empty} (t : Tree L m A) (d : Nat) :
    (t.render (fun _ e => .br 0 e.free) d).lsubst (pairAt d) = t.render paired d := by
  induction t generalizing d with
  | leaf e => rfl
  | test l r hl hr => exact congrArg₂ (Region.case (.var 0)) (hl (d+1)) (hr (d+1))
  | ask label q l r hl hr =>
    exact congrArg₂ (Region.case (.op (.ask label) (literal q))) (hl (d+1)) (hr (d+1))

private theorem pair_drop {A : Ty Empty} (t : Tree L m A) (d : Nat) :
    (t.render paired d).lsubst (fun _ => dropCase) = t.render dropPair d := by
  induction t generalizing d with
  | leaf e => rfl
  | test l r hl hr => exact congrArg₂ (Region.case (.var 0)) (hl (d+1)) (hr (d+1))
  | ask label q l r hl hr =>
    exact congrArg₂ (Region.case (.op (.ask label) (literal q))) (hl (d+1)) (hr (d+1))

theorem literal_rename (q : Bool) (ρ : Nat → Nat) : (literal q).rename ρ = literal q :=
  (Payload.bit q).rename ρ

theorem literal_subst (q : Bool) (θ : Nat → Tm Instr) : (literal q).subst θ = literal q :=
  (Payload.bit q).subst θ

theorem free_rename {A : Ty Empty} (t : Tree L m A) (d : Nat) (ρ : Nat → Nat) (h : ρ 0 = 0) :
    (t.render (fun _ e => .br 0 e.free) d).renameVars ρ = t.render (fun _ e => .br 0 e.free) d := by
  induction t generalizing d ρ with
  | leaf e => exact congrArg (Region.br 0) (e.rename_free ρ)
  | test l r hl hr => simp [Tree.render, Region.renameVars, Tm.rename, h, hl _ (lift ρ) rfl, hr _ (lift ρ) rfl]
  | ask label q l r hl hr =>
    simp [Tree.render, Region.renameVars, Tm.rename, literal_rename, hl _ (lift ρ) rfl, hr _ (lift ρ) rfl]

theorem free_subst {A : Ty Empty} (t : Tree L m A) (d : Nat) (θ : Nat → Tm Instr) (h : θ 0 = .var 0) :
    (t.render (fun _ e => .br 0 e.free) d).substVars θ = t.render (fun _ e => .br 0 e.free) d := by
  induction t generalizing d θ with
  | leaf e => exact congrArg (Region.br 0) (e.subst_free θ)
  | test l r hl hr => simp [Tree.render, Region.substVars, Tm.subst, h, hl _ (Tm.liftSubst θ) rfl, hr _ (Tm.liftSubst θ) rfl]
  | ask label q l r hl hr =>
    simp [Tree.render, Region.substVars, Tm.subst, literal_subst, hl _ (Tm.liftSubst θ) rfl, hr _ (Tm.liftSubst θ) rfl]

private theorem lift_carry (c locals : Nat) :
    liftLSubstVars (carryExit (Φ := Instr) c locals) = carryExit (c+1) locals := by
  funext i
  by_cases h : i < locals <;>
    simp [liftLSubstVars, carryExit, h, Region.renameVars, Tm.rename, lift]

private theorem packed_route {A : Ty Empty} (t : Tree L m A) (d : Nat) :
    (t.render (fun _ => Edge.packed) d).lsubst (carryExit (d+1) L.length) = t.render routed d := by
  induction t generalizing d with
  | leaf e =>
    cases e with
    | out i b =>
      simp [Tree.render, Edge.packed, Region.lsubst, carryExit, Region.substVars, Tm.subst, Tm.singleSubst, Tm.consSubst, routed]
    | next h a =>
      have lt := (List.getElem?_eq_some_iff.1 h).1
      simp [Tree.render, Edge.packed, Region.lsubst, carryExit, lt, Region.substVars, Tm.subst, Tm.singleSubst, Tm.consSubst, routed]
  | test l r hl hr => simp only [Tree.render, Region.lsubst, lift_carry, hl, hr]
  | ask label q l r hl hr => simp only [Tree.render, Region.lsubst, lift_carry, hl, hr]

private theorem routed_rename {A : Ty Empty} (t : Tree L m A) (d : Nat) (ρ : Nat → Nat)
    (h : ρ 0 = 0) (cap : ρ (d+1) = d+1) :
    (t.render routed d).renameVars ρ = t.render routed d := by
  induction t generalizing d ρ with
  | leaf e =>
    cases e with
    | out i b => simp [Tree.render, routed, Region.renameVars, Tm.rename, literal_rename]
    | next h a => simp [Tree.render, routed, Region.renameVars, Tm.rename, cap]
  | test l r hl hr =>
    simp [Tree.render, Region.renameVars, Tm.rename, h,
      hl (d+1) (lift ρ) rfl (congrArg Nat.succ cap), hr (d+1) (lift ρ) rfl (congrArg Nat.succ cap)]
  | ask label q l r hl hr =>
    simp [Tree.render, Region.renameVars, Tm.rename, literal_rename,
      hl (d+1) (lift ρ) rfl (congrArg Nat.succ cap), hr (d+1) (lift ρ) rfl (congrArg Nat.succ cap)]

private theorem drop_route {A : Ty Empty} (t : Tree L m A) (d : Nat) {Γ : VCtx (Ty Empty)}
    (h : At (A :: Γ) (d+1) Bit) :
    Paper.Eqv (A :: Γ) (t.render dropPair d) (t.render routed d)
      [Silmaril.coprod Y (Silmaril.product Bit P)] := by
  induction t generalizing d Γ with
  | leaf a =>
    cases a with
    | out i b => exact dropCase_return h (tag_value (SSA.FiniteSum.at_ofFn (fun _ => Bit) i) (literal_value b))
    | next hi a => exact dropCase_jump h (tag_value hi a.value)
  | test l r hl hr => exact .case (.var (i := 0) rfl) (hl (d+1) h) (hr (d+1) h)
  | ask label q l r hl hr => exact .case (.op (literal_value q).hasType) (hl (d+1) h) (hr (d+1) h)

theorem row_lift {A : Ty Empty} (t : Tree L m A) :
    Paper.Eqv [Silmaril.product Bit A] (seqRegion (whiskerLeftRegion t.free) dropCase)
      (Paper.RetainedLet.unpackBody (t.packed.lsubst (carryExit 1 L.length)))
      [Silmaril.coprod Y (Silmaril.product Bit P)] := by
  unfold seqRegion whiskerLeftRegion whiskerLeftBody Paper.RetainedLet.unpackBody Tree.free Tree.packed
  rw [free_rename _ _ _ rfl, show (fun _ : Nat => Region.br 0 (.pair (.var 2) (.var 0)) : Nat → Region Instr) = pairAt 0 from rfl,
    free_pair, packed_route (d := 0), routed_rename t 0 (lift (lift Nat.succ)) rfl rfl]
  change Paper.Eqv _ (.let₂ (.var 0) ((t.render paired 0).lsubst (fun _ => dropCase))) _ _
  rw [pair_drop]
  exact .let₂ (A := Bit) (B := A) (.var rfl) (drop_route t 0 rfl)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.SplitReplay
