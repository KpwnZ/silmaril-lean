module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Defs

/-! # One-request positional tables with ordered Bit exits -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits

open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

abbrev Bits (n : Nat) : LCtx (Ty Empty) := List.ofFn (fun _ : Fin n => Bit)

variable {K L m : Nat}

/-- Each reply arm chooses a local header or an original outward position. -/
inductive Leaf (K m : Nat)
  | jump (i : Fin (K + 1))
  | exit (i : Fin m)

/-- Row maps change only the local destinations. -/
def Leaf.map (f : Fin (K + 1) → Fin (L + 1)) : Leaf K m → Leaf L m
  | .jump i => .jump (f i)
  | .exit i => .exit i

def Leaf.index : Leaf K m → Nat
  | .jump i => i.val
  | .exit i => K + 1 + i.val

abbrev ResultTy (m : Nat) : Ty Empty := packedExitType (Bits m)

def Leaf.fin (b : Leaf K m) : Fin (K + 1 + m) :=
  ⟨b.index, by cases b with
    | jump i => exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
    | exit i => exact Nat.add_lt_add_left i.isLt _⟩

/-- Each original outward position has its own constructor tag, even
when its payload type agrees with all the other positions. -/
def Leaf.packed : Leaf K m → Region signature.Instr
  | .jump i => .br i.val (.var 0)
  | .exit i => .br (K + 1) (packedExitArg i.val (.var 0))

/-- The newest reply Bit is the payload of either kind of transfer. -/
structure Table (K m : Nat) where
  start : Fin (K + 1)
  label : Fin (K + 1) → Bool
  branch : Fin (K + 1) → Bool → Leaf K m

def Table.entry (t : Table K m) : Region signature.Instr := .br t.start.val (.var 0)

def Table.blocks (t : Table K m) (i : Fin (K + 1)) : Region signature.Instr :=
  .case (.op (.ask (t.label i)) (.var 0)) (.br (t.branch i false).index (.var 0)) (.br (t.branch i true).index (.var 0))

/-- The literal CFG with original numbered outward labels. -/
def Table.source (t : Table K m) : Region signature.Instr := .cfg t.entry (K + 1) t.blocks

/-- The same table in the scoped positional graph syntax. -/
def Table.flat (t : Table K m) : LambdaSSA.FiniteCFG signature.Instr (K + 1) m 1 where
  entry := .br (Leaf.fin (.jump t.start)) (.bv 0)
  block i := .case (.op (.ask (t.label i)) (.bv 0))
    (.br (t.branch i false).fin (.bv 0)) (.br (t.branch i true).fin (.bv 0))

theorem Table.flat_erase (t : Table K m) : t.flat.erase = t.source := rfl

def Table.packedBlocks (t : Table K m) (i : Fin (K + 1)) : Region signature.Instr :=
  .case (.op (.ask (t.label i)) (.var 0)) (t.branch i false).packed (t.branch i true).packed

private theorem at_local {D : LCtx (Ty Empty)} (i : Fin (K + 1)) : At (Bits (K + 1) ++ D) i.val Bit :=
  (List.getElem?_append_left (by simp)).trans (atBit i)

private theorem at_out (i : Fin m) : At (Bits (K + 1) ++ Bits m) (K + 1 + i.val) Bit := by
  rw [At, List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  exact SSA.FiniteSum.at_ofFn (fun _ : Fin m => Bit) i

theorem exit_value (i : Fin m) {Γ : VCtx (Ty Empty)} :
    Tm.BranchValue (Bit :: Γ) (packedExitArg i.val (.var 0) : Tm signature.Instr) (ResultTy m) := by
  cases packExits_valueFamily (Φ := signature.Instr) Γ (Bits m)
      (SSA.FiniteSum.at_ofFn (fun _ : Fin m => Bit) i) with
  | br ho hv =>
    cases Option.some.inj ho
    exact hv

theorem leaf_typed {Γ : VCtx (Ty Empty)} (b : Leaf K m) :
    ValueBranches (Bit :: Γ) (.br b.index (.var 0) : Region signature.Instr) (Bits (K + 1) ++ Bits m) := by
  cases b with
  | jump i => exact .br (at_local i) (.var (i := 0) rfl)
  | exit i => exact .br (at_out i) (.var (i := 0) rfl)

theorem leaf_packed_typed {Γ : VCtx (Ty Empty)} (b : Leaf K m) :
    ValueBranches (Bit :: Γ) b.packed (Bits (K + 1) ++ [ResultTy m]) := by
  cases b with
  | jump i => exact .br (at_local i) (.var (i := 0) rfl)
  | exit i => exact .br (ℓ := K + 1) (by simp [At, Bits]) (exit_value i)

theorem Table.entry_typed (t : Table K m) {D : LCtx (Ty Empty)} :
    ValueBranches [Bit] t.entry (Bits (K + 1) ++ D) :=
  .br (at_local t.start) (.var (i := 0) rfl)

theorem Table.blocks_typed (t : Table K m) (i : Fin (K + 1)) :
    ValueBranches [Bit, Bit] (t.blocks i) (Bits (K + 1) ++ Bits m) :=
  .case (A := Bit) (B := Bit) (.op (.var (i := 0) rfl))
    (leaf_typed (t.branch i false)) (leaf_typed (t.branch i true))

theorem Table.packedBlocks_typed (t : Table K m) (i : Fin (K + 1)) :
    ValueBranches [Bit, Bit] (t.packedBlocks i) (Bits (K + 1) ++ [ResultTy m]) :=
  .case (A := Bit) (B := Bit) (.op (.var (i := 0) rfl))
    (leaf_packed_typed (t.branch i false)) (leaf_packed_typed (t.branch i true))

theorem Table.source_typed (t : Table K m) : ValueBranches [Bit] t.source (Bits m) :=
  .cfg (fun _ => Bit) t.entry_typed t.blocks_typed

/-- A row simulation preserves the exact outward position on both
reply arms, as well as their opcode and the local route. -/
structure RowMap (s : Table K m) (t : Table L m) (f : Fin (K + 1) → Fin (L + 1)) : Prop where
  start : f s.start = t.start
  opcode : ∀ i, s.label i = t.label (f i)
  branch : ∀ i flag, (s.branch i flag).map f = t.branch (f i) flag

/-- Branch matching up to a relation on the local headers. -/
inductive Leaf.Matches (R : Fin (K + 1) → Fin (L + 1) → Prop) : Leaf K m → Leaf L m → Prop
  | exit (i : Fin m) : Matches R (.exit i) (.exit i)
  | jump {i j} : R i j → Matches R (.jump i) (.jump j)

structure Bisimulation (s : Table K m) (t : Table L m) (R : Fin (K + 1) → Fin (L + 1) → Prop) : Prop where
  start : R s.start t.start
  opcode : ∀ i j, R i j → s.label i = t.label j
  branch : ∀ i j, R i j → ∀ flag, Leaf.Matches R (s.branch i flag) (t.branch j flag)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits
