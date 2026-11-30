module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Example.Defs

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Defs

public import Mathlib.Algebra.BigOperators.Fin

/-! # Positional tables of finite latest-reply request trees -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees

open Paper.WithCaseBind.BitQuery (signature)
open NTable.ClosedTail.Example (exitRoute exitRoute_typed UnitExits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

/-- The original bare Bit return, or an ordered list of Bit returns. -/
inductive Exits
  | single
  | ordered (count : Nat)

abbrev Exits.context : Exits → LCtx (Ty Empty)
  | .single => [Bit]
  | .ordered m => OrderedExits.Bits m

abbrev Exits.result : Exits → Ty Empty
  | .single => Bit
  | .ordered m => OrderedExits.ResultTy m

abbrev Exits.Index : Exits → Type
  | .single => Unit
  | .ordered m => Fin m

abbrev Leaf (K : Nat) : Exits → Type
  | .single => NLeaf K
  | .ordered m => OrderedExits.Leaf K m

variable {K M m : Nat} {E : Exits}

def Leaf.localTarget (i : Fin (K + 1)) : (E : Exits) → Leaf K E
  | .single => NLeaf.goto i
  | .ordered _ => OrderedExits.Leaf.jump i

def Leaf.outwardTarget : (E : Exits) → E.Index → Leaf K E
  | .single, _ => NLeaf.exit
  | .ordered _, i => OrderedExits.Leaf.exit i

def Leaf.rename (f : Fin (K + 1) → Fin (M + 1)) : (E : Exits) → Leaf K E → Leaf M E
  | .single, b => NLeaf.rename f b
  | .ordered _, b => OrderedExits.Leaf.map f b

def Leaf.index : (E : Exits) → Leaf K E → Nat
  | .single, b => NLeaf.idx b
  | .ordered _, b => OrderedExits.Leaf.index b

def Exits.arg : (E : Exits) → E.Index → Tm signature.Instr
  | .single, _ => .var 0
  | .ordered _, i => packedExitArg i.val (.var 0)

def Leaf.packed : (E : Exits) → Leaf K E → Region signature.Instr
  | .single, b => .br b.idx (.var 0)
  | .ordered _, b => OrderedExits.Leaf.packed b

def Leaf.free : (E : Exits) → Leaf K E → Region signature.Instr
  | .single, b => NLeaf.free b
  | .ordered _, OrderedExits.Leaf.exit i => .br 0 (.inl (packedExitArg i.val (.var 0)))
  | .ordered _, OrderedExits.Leaf.jump j => .br 0 (.inr (packedExitArg j.val (.var 0)))

/-- A finite binary tree. A request queries the newest Bit. Its tag selects
an arm, whose input is exactly the new reply payload. -/
inductive Tree (K : Nat) (E : Exits := .single) where
  | leaf (target : Leaf K E)
  | ask (opcode : Bool) (left right : Tree K E)

def Tree.rename (f : Fin (K + 1) → Fin (M + 1)) : Tree K E → Tree M E
  | .leaf b => .leaf (Leaf.rename f E b)
  | .ask l a b => .ask l (a.rename f) (b.rename f)

def Tree.requests : Tree K E → Nat
  | .leaf _ => 0
  | .ask _ a b => 1 + a.requests + b.requests

/-- Write a tree with the supplied code at its leaves. -/
def Tree.render (leaf : Leaf K E → Region signature.Instr) : Tree K E → Region signature.Instr
  | .leaf b => leaf b
  | .ask l a b => .case (.op (.ask l) (.var 0)) (a.render leaf) (b.render leaf)

theorem Tree.render_typed {Λ : LCtx (Ty Empty)} {f : Leaf K E → Region signature.Instr}
    (hf : ∀ (Γ : VCtx (Ty Empty)) b, ValueBranches (Bit :: Γ) (f b) Λ) :
    ∀ (t : Tree K E) (Γ : VCtx (Ty Empty)), ValueBranches (Bit :: Γ) (t.render f) Λ
  | .leaf b, Γ => hf Γ b
  | .ask _ a b, Γ => .case (A := Bit) (B := Bit) (.op (.var (i := 0) rfl))
      (a.render_typed hf (Bit :: Γ)) (b.render_typed hf (Bit :: Γ))

def Tree.block (t : Tree K E) : Region signature.Instr :=
  t.render (fun b => .br (Leaf.index E b) (.var 0))

def Tree.packed (t : Tree K E) : Region signature.Instr := t.render (Leaf.packed E)
def Tree.free (t : Tree K E) : Region signature.Instr := t.render (Leaf.free E)

/-- Every positional header is guarded by its first request. -/
structure Table (K : Nat) (E : Exits := .single) where
  label : Fin (K + 1) → Bool
  arm : Fin (K + 1) → Bool → Tree K E
  start : Fin (K + 1)

def Table.row (t : Table K E) (i : Fin (K + 1)) : Tree K E :=
  .ask (t.label i) (t.arm i false) (t.arm i true)

def Table.blocks (t : Table K E) (i : Fin (K + 1)) : Region signature.Instr := (t.row i).block
def Table.packedBlocks (t : Table K E) (i : Fin (K + 1)) : Region signature.Instr := (t.row i).packed

def Table.entry (t : Table K E) : Region signature.Instr := .br t.start.val (.var 0)

def Table.source (t : Table K E) : Region signature.Instr := .cfg t.entry (K + 1) t.blocks
def Table.packed (t : Table K E) : Region signature.Instr := .cfg t.entry (K + 1) t.packedBlocks

theorem Table.entry_typed (t : Table K E) {D : LCtx (Ty Empty)} :
    ValueBranches [Bit] t.entry (OrderedExits.Bits (K + 1) ++ D) :=
  .br (ℓ := t.start.val) (A := Bit)
    ((List.getElem?_append_left (by simp)).trans (atBit t.start)) (.var (i := 0) rfl)

theorem Table.blocks_typed (t : Table K E) (i : Fin (K + 1)) :
    ValueBranches [Bit, Bit] (t.blocks i) (OrderedExits.Bits (K + 1) ++ E.context) := by
  apply (t.row i).render_typed _ [Bit]
  cases E
  · exact fun _ => nleaf_typed
  · exact fun _ => OrderedExits.leaf_typed

theorem Table.source_typed (t : Table K E) : ValueBranches [Bit] t.source E.context :=
  .cfg (fun _ => Bit) t.entry_typed t.blocks_typed

theorem Table.packedBlocks_typed (t : Table K E) (i : Fin (K + 1)) :
    ValueBranches [Bit, Bit] (t.packedBlocks i) (OrderedExits.Bits (K + 1) ++ [E.result]) := by
  apply (t.row i).render_typed _ [Bit]
  cases E
  · exact fun _ => nleaf_typed
  · exact fun _ => OrderedExits.leaf_packed_typed

theorem Table.packed_typed (t : Table K E) : ValueBranches [Bit] t.packed [E.result] :=
  .cfg (fun _ => Bit) t.entry_typed t.packedBlocks_typed

def Table.withExit (t : Table K) : Region signature.Instr := t.source.lsubst (fun _ => exitRoute)

theorem Table.withExit_typed (t : Table K) : ValueBranches [Bit] t.withExit UnitExits :=
  t.source_typed.lsubst (fun _ _ hi =>
    (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ exitRoute_typed)

/-- Place a nested request at positional row zero. All old headers keep
their order in the tail, and the selected arm jumps to the new row with
its actual reply payload. -/
def Table.outline (t : Table K E) (i : Fin (K + 1)) (tag l : Bool) (a b : Tree K E) : Table (K + 1) E where
  label := Fin.cases l t.label
  arm := Fin.cases (fun flag => (if flag then b else a).rename Fin.succ)
    (fun j flag => if j = i ∧ flag = tag then .leaf (Leaf.localTarget 0 E) else (t.arm j flag).rename Fin.succ)
  start := t.start.succ

def NTable.trees (t : NTable K) : Table K := ⟨t.label, fun i tag => .leaf (t.branch i tag), t.start⟩

theorem NTable.trees_source (t : NTable K) : (NTable.trees t).source = t.source := rfl

def ofOrdered (t : OrderedExits.Table K m) : Table K (.ordered m) :=
  ⟨t.label, fun i tag => .leaf (t.branch i tag), t.start⟩

theorem ofOrdered_source (t : OrderedExits.Table K m) : (ofOrdered t).source = t.source := rfl

/-- The one-request output type for each outward interface. -/
abbrev Flat (K : Nat) : Exits → Type
  | .single => NTable K
  | .ordered m => OrderedExits.Table K m

def Flat.trees : (E : Exits) → Flat K E → Table K E
  | .single, d => NTable.trees d
  | .ordered _, d => ofOrdered d

def Flat.ofLeaves (label : Fin (K + 1) → Bool) (start : Fin (K + 1)) :
    (E : Exits) → (Fin (K + 1) → Bool → Leaf K E) → Flat K E
  | .single, branch => ⟨label, branch, start⟩
  | .ordered _, branch => ⟨start, label, branch⟩

def Flat.start : (E : Exits) → Flat K E → Fin (K + 1)
  | .single, d => NTable.start d
  | .ordered _, d => OrderedExits.Table.start d

open scoped BigOperators in
/-- The number of requests still nested under positional headers. -/
def Table.nestedRequests (t : Table K E) : Nat :=
  ∑ i : Fin (K + 1), ((t.arm i false).requests + (t.arm i true).requests)

/-- A sequence of literal node allocations. Each step places exactly
one nested request at the front and shifts every old position once. -/
inductive Allocates {E : Exits} : {K M : Nat} → Table K E → Flat M E → Prop
  | done {K : Nat} (d : Flat K E) : Allocates (Flat.trees E d) d
  | outline {K M : Nat} {t : Table K E} {d : Flat M E} {i : Fin (K + 1)} {tag opcode : Bool}
      {l r : Tree K E} (selected : t.arm i tag = .ask opcode l r)
      (rest : Allocates (t.outline i tag opcode l r) d) : Allocates t d

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees
