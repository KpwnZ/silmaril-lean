module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Example.Defs

public import Mathlib.Algebra.BigOperators.Fin

/-! # Positional tables of finite latest-reply request trees -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees

open Paper.WithCaseBind.BitQuery (signature)
open NTable.ClosedTail.Example (exitRoute exitRoute_typed UnitExits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K M : Nat}

/-- A finite binary tree. A request queries the newest Bit. Its tag selects
an arm, whose input is exactly the new reply payload. -/
inductive Tree (K : Nat) where
  | leaf (target : NLeaf K)
  | ask (opcode : Bool) (left right : Tree K)

def Tree.rename (f : Fin (K + 1) → Fin (M + 1)) : Tree K → Tree M
  | .leaf b => .leaf (b.rename f)
  | .ask l a b => .ask l (a.rename f) (b.rename f)

def Tree.requests : Tree K → Nat
  | .leaf _ => 0
  | .ask _ a b => 1 + a.requests + b.requests

/-- Write a tree with the supplied code at its leaves. -/
def Tree.render (leaf : NLeaf K → Region signature.Instr) : Tree K → Region signature.Instr
  | .leaf b => leaf b
  | .ask l a b => .case (.op (.ask l) (.var 0)) (a.render leaf) (b.render leaf)

theorem Tree.render_typed {Λ : LCtx (Ty Empty)} {f : NLeaf K → Region signature.Instr}
    (hf : ∀ (Γ : VCtx (Ty Empty)) b, ValueBranches (Bit :: Γ) (f b) Λ) :
    ∀ (t : Tree K) (Γ : VCtx (Ty Empty)), ValueBranches (Bit :: Γ) (t.render f) Λ
  | .leaf b, Γ => hf Γ b
  | .ask _ a b, Γ => .case (A := Bit) (B := Bit) (.op (.var (i := 0) rfl))
      (a.render_typed hf (Bit :: Γ)) (b.render_typed hf (Bit :: Γ))

def Tree.block (t : Tree K) : Region signature.Instr := t.render (fun b => .br b.idx (.var 0))
def Tree.free (t : Tree K) : Region signature.Instr := t.render NLeaf.free

/-- Every positional header is guarded by its first request. -/
structure Table (K : Nat) where
  label : Fin (K + 1) → Bool
  arm : Fin (K + 1) → Bool → Tree K
  start : Fin (K + 1)

def Table.row (t : Table K) (i : Fin (K + 1)) : Tree K :=
  .ask (t.label i) (t.arm i false) (t.arm i true)

def Table.blocks (t : Table K) (i : Fin (K + 1)) : Region signature.Instr := (t.row i).block

def Table.source (t : Table K) : Region signature.Instr :=
  .cfg (.br t.start.val (.var 0)) (K + 1) t.blocks

theorem Table.entry_typed (t : Table K) :
    ValueBranches [Bit] (.br t.start.val (.var 0) : Region signature.Instr)
      (List.ofFn (fun _ : Fin (K + 1) => Bit) ++ [Bit]) :=
  .br (ℓ := t.start.val) (A := Bit) (atBlock t.start) (.var (i := 0) rfl)

theorem Table.blocks_typed (t : Table K) (i : Fin (K + 1)) :
    ValueBranches [Bit, Bit] (t.blocks i) (List.ofFn (fun _ : Fin (K + 1) => Bit) ++ [Bit]) :=
  (t.row i).render_typed (fun _ => nleaf_typed) [Bit]

theorem Table.source_typed (t : Table K) : ValueBranches [Bit] t.source [Bit] :=
  .cfg (fun _ => Bit) t.entry_typed t.blocks_typed

def Table.withExit (t : Table K) : Region signature.Instr := t.source.lsubst (fun _ => exitRoute)

theorem Table.withExit_typed (t : Table K) : ValueBranches [Bit] t.withExit UnitExits :=
  t.source_typed.lsubst (fun _ _ hi =>
    (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ exitRoute_typed)

/-- Place a nested request at positional row zero. All old headers keep
their order in the tail, and the selected arm jumps to the new row with
its actual reply payload. -/
def Table.outline (t : Table K) (i : Fin (K + 1)) (tag l : Bool) (a b : Tree K) : Table (K + 1) where
  label := Fin.cases l t.label
  arm := Fin.cases (fun flag => (if flag then b else a).rename Fin.succ)
    (fun j flag => if j = i ∧ flag = tag then .leaf (.goto 0) else (t.arm j flag).rename Fin.succ)
  start := t.start.succ

def NTable.trees (t : NTable K) : Table K := ⟨t.label, fun i tag => .leaf (t.branch i tag), t.start⟩

theorem NTable.trees_source (t : NTable K) : (NTable.trees t).source = t.source := rfl

open scoped BigOperators in
/-- The number of requests still nested under positional headers. -/
def Table.nestedRequests (t : Table K) : Nat :=
  ∑ i : Fin (K + 1), ((t.arm i false).requests + (t.arm i true).requests)

/-- A sequence of literal node allocations. Each step places exactly
one nested request at the front and shifts every old position once. -/
inductive Allocates : {K M : Nat} → Table K → NTable M → Prop
  | done {K : Nat} (d : NTable K) : Allocates (NTable.trees d) d
  | outline {K M : Nat} {t : Table K} {d : NTable M} {i : Fin (K + 1)} {tag opcode : Bool} {l r : Tree K}
      (selected : t.arm i tag = .ask opcode l r)
      (rest : Allocates (t.outline i tag opcode l r) d) : Allocates t d

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees
