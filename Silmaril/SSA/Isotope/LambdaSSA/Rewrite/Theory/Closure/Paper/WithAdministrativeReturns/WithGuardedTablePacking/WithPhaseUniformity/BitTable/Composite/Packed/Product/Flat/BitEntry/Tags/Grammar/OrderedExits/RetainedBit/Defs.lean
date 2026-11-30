module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Defs

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Defs

/-! # Positional Bit tables that retain their incoming Bit across a request -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit

open Silmaril.Elgot (iter)
open Paper.WithCaseBind.BitQuery (signature constructorBit constructorBit_value Trace queryBit)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)
open TwoExitPoll (Result encodeBit)
open BitLoop.Prefix (prefixRequest)
open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit)

abbrev Instr := signature.Instr

variable {K m : Nat}

/-- The pure query and reply computations are presented by truth tables.
The target and the Bit passed to it are selected from the original
incoming Bit, the reply tag, and the reply payload. -/
structure Table (K m : Nat) where
  start : Fin (K + 1)
  label : Fin (K + 1) → Bool
  query : Fin (K + 1) → Bool → Bool
  action : Fin (K + 1) → Bool → Bool → Bool → OrderedExits.Leaf K m × Bool

/-- A literal Bit with a unit payload. -/
def literal (b : Bool) : Tm Instr := constructorBit b .unit

theorem literal_value {Γ : VCtx (Ty Empty)} (b : Bool) : Tm.BranchValue Γ (literal b) Bit :=
  constructorBit_value b .unit

/-- A pure query term, evaluated as the actual operand of the request. -/
def queryTerm (f : Bool → Bool) : Tm Instr :=
  .case (.var 0) (literal (f false)) (literal (f true))

/-- The literal transfer uses the computed Bit, including at outward
positions with the same type. -/
def transfer (a : OrderedExits.Leaf K m × Bool) : Region Instr :=
  .br a.1.index (literal a.2)

private theorem at_exit (D : LCtx (Ty Empty)) (i : Fin m) : At (D ++ Bits m) (D.length + i.val) Bit := by
  rw [At, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact SSA.FiniteSum.at_ofFn (fun _ : Fin m => Bit) i

theorem at_header (i : Fin (K+1)) : At (Bits (K+1) ++ Bits m) i.val Bit :=
  (List.getElem?_append_left (by simp [Bits])).trans (SSA.FiniteSum.at_ofFn (fun _ => Bit) i)

theorem transfer_typed {Γ : VCtx (Ty Empty)} : (a : OrderedExits.Leaf K m × Bool) →
    ValueBranches Γ (transfer a) (Bits (K+1) ++ Bits m)
  | (.jump j,b) => .br (at_header j) (literal_value b)
  | (.exit e,b) => .br (by simpa only [List.length_ofFn, OrderedExits.Leaf.index] using at_exit (Bits (K+1)) e) (literal_value b)

/-- The incoming Bit is already known. Split the reply payload to select
its exact target and output Bit. The tested index depends on whether
the incoming Bit is still under a binder. -/
def payloadCase (index : Nat) (a : Bool → OrderedExits.Leaf K m × Bool) : Region Instr :=
  .case (.var index) (transfer (a false)) (transfer (a true))

theorem payloadCase_typed {Γ : VCtx (Ty Empty)} {index : Nat} (h : At Γ index Bit)
    (a : Bool → OrderedExits.Leaf K m × Bool) : ValueBranches Γ (payloadCase index a) (Bits (K+1) ++ Bits m) :=
  .case (.var h) (transfer_typed (a false)) (transfer_typed (a true))

/-- Under the reply binder, the original incoming Bit is still at index
one. Under its unit payload binder, the reply Bit is at index one. -/
def Table.arm (t : Table K m) (i : Fin (K+1)) (tag : Bool) : Region Instr :=
  .case (.var 1) (payloadCase 1 (t.action i false tag)) (payloadCase 1 (t.action i true tag))

theorem Table.arm_typed (t : Table K m) (i : Fin (K+1)) (tag : Bool) {Γ : VCtx (Ty Empty)} :
    ValueBranches (Bit :: Bit :: Γ) (t.arm i tag) (Bits (K+1) ++ Bits m) :=
  .case (.var (i := 1) rfl) (payloadCase_typed (index := 1) rfl _) (payloadCase_typed (index := 1) rfl _)

def Table.block (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  .case (.op (.ask (t.label i)) (queryTerm (t.query i))) (t.arm i false) (t.arm i true)

theorem Table.block_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit, Bit] (t.block i) (Bits (K+1) ++ Bits m) :=
  .case (.op (.case (.var (i := 0) rfl)
    (literal_value (t.query i false)).hasType (literal_value (t.query i true)).hasType))
      (t.arm_typed i false) (t.arm_typed i true)

/-- A written CFG at any original local position. -/
def Table.enter (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  .cfg (.br i.val (.var 0)) (K+1) t.block

def Table.source (t : Table K m) : Region Instr := t.enter t.start

theorem Table.enter_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit] (t.enter i) (Bits m) :=
  .cfg (fun _ => Bit) (.br (at_header i) (.var (i := 0) rfl)) t.block_typed

theorem Table.source_typed (t : Table K m) : ValueBranches [Bit] t.source (Bits m) :=
  t.enter_typed t.start

/-- A residual row queries a constant. Neither reply arm reads the
incoming Bit or redirects the outward position. -/
def Table.residual (t : Table K m) (i : Fin (K+1)) (q : Bool) : Region Instr :=
  .case (.op (.ask (t.label i)) (literal (t.query i q)))
    (payloadCase 0 (t.action i q false)) (payloadCase 0 (t.action i q true))

theorem Table.residual_typed (t : Table K m) (i : Fin (K+1)) (q : Bool) (Γ : VCtx (Ty Empty)) :
    ValueBranches Γ (t.residual i q) (Bits (K+1) ++ Bits m) :=
  .case (.op (literal_value (t.query i q)).hasType)
    (payloadCase_typed (index := 0) rfl _) (payloadCase_typed (index := 0) rfl _)

/-- Each original label is a pure dispatcher for its two residual
rows. A local transfer selects the next residual by its literal Bit. -/
def Table.dispatch (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  .case (.var 0) (t.residual i false) (t.residual i true)

theorem Table.dispatch_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit, Bit] (t.dispatch i) (Bits (K+1) ++ Bits m) :=
  .case (.var (i := 0) rfl) (t.residual_typed i false _) (t.residual_typed i true _)

/-- Split both public inputs in the literal entry. This uses the original
positional labels and the same outward interface as `enter`. -/
def Table.specialized (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  .cfg (.case (.var 0) (.br i.val (constructorBit false (.var 0))) (.br i.val (constructorBit true (.var 0)))) (K+1) t.dispatch

theorem Table.specialized_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit] (t.specialized i) (Bits m) :=
  .cfg (fun _ => Bit) (.case (.var (i := 0) rfl)
    (.br (at_header i) (constructorBit_value false (.var (i := 0) rfl))) (.br (at_header i) (constructorBit_value true (.var (i := 0) rfl)))) t.dispatch_typed

/-- One residual state for each original header and incoming Bit. -/
abbrev State (K : Nat) := Fin (K + 1) × Bool
abbrev count (K : Nat) := (K + 1) + (K + 1)

def residualIndex (s : State K) : Fin (count K) :=
  if s.2 then Fin.natAdd (K+1) s.1 else s.1.castAdd (K+1)

def residualState (i : Fin (count K)) : State K :=
  Fin.addCases (fun j => (j,false)) (fun j => (j,true)) i

@[simp] theorem residualState_index : (s : State K) → residualState (residualIndex s) = s
  | (i,false) => Fin.addCases_left i
  | (i,true) => Fin.addCases_right i

@[simp] theorem residualIndex_state (i : Fin (count K)) : residualIndex (residualState i) = i := by
  induction i using Fin.addCases with
  | left i => rw [residualState, Fin.addCases_left]; rfl
  | right i => rw [residualState, Fin.addCases_right]; rfl

abbrev Units (n : Nat) : LCtx (Ty Empty) := List.ofFn (fun _ : Fin n => Ty.unit)

private theorem at_unit {D : LCtx (Ty Empty)} {n : Nat} (i : Fin n) : At (Units n ++ D) i.val Ty.unit :=
  (List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)).trans
    (SSA.FiniteSum.at_ofFn (fun _ => Ty.unit) i)

def splitTransfer (a : OrderedExits.Leaf K m × Bool) : Region Instr :=
  match a.1 with
  | .jump j => .br (residualIndex (j,a.2)).val .unit
  | .exit e => .br (count K + e.val) (literal a.2)

theorem splitTransfer_typed {Γ : VCtx (Ty Empty)} : (a : OrderedExits.Leaf K m × Bool) →
    ValueBranches Γ (splitTransfer a) (Units (count K) ++ Bits m)
  | (.jump j,b) => .br (at_unit (residualIndex (j,b))) .unit
  | (.exit e,b) => .br (by simpa only [List.length_ofFn] using at_exit (Units (count K)) e) (literal_value b)

/-- A physical residual header has a Unit parameter. Local transfers
use the target's positional index to encode the computed Bit. -/
def Table.splitBlock (t : Table K m) (s : State K) : Region Instr :=
  .case (.op (.ask (t.label s.1)) (literal (t.query s.1 s.2)))
    (.case (.var 0) (splitTransfer (t.action s.1 s.2 false false)) (splitTransfer (t.action s.1 s.2 false true)))
    (.case (.var 0) (splitTransfer (t.action s.1 s.2 true false)) (splitTransfer (t.action s.1 s.2 true true)))

theorem Table.splitBlock_typed (t : Table K m) (s : State K) :
    ValueBranches [Ty.unit,Bit] (t.splitBlock s) (Units (count K) ++ Bits m) :=
  .case (.op (literal_value (t.query s.1 s.2)).hasType)
    (.case (.var (i := 0) rfl) (splitTransfer_typed _) (splitTransfer_typed _))
    (.case (.var (i := 0) rfl) (splitTransfer_typed _) (splitTransfer_typed _))

/-- A literal compact entry to the doubled positional graph. -/
def Table.split (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  .cfg (.case (.var 0) (.br (residualIndex (i,false)).val .unit)
    (.br (residualIndex (i,true)).val .unit)) (count K) (fun j => t.splitBlock (residualState j))

theorem Table.split_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit] (t.split i) (Bits m) :=
  .cfg (fun _ => Ty.unit) (.case (.var (i := 0) rfl)
    (.br (at_unit (residualIndex (i,false))) .unit) (.br (at_unit (residualIndex (i,true))) .unit))
    (fun j => t.splitBlock_typed (residualState j))

def follow (a : OrderedExits.Leaf K m × Bool) : Result ⊕ State K :=
  match a.1 with
  | .exit e => .inl (e.val, encodeBit (bit a.2))
  | .jump j => .inr (j, a.2)

noncomputable def Table.step (t : Table K m) (s : State K) : Trace (Result ⊕ State K) :=
  prefixRequest (t.label s.1) (bit (t.query s.1 s.2)) >>= fun
    | .inl p => pure (follow (t.action s.1 s.2 false (queryBit p)))
    | .inr p => pure (follow (t.action s.1 s.2 true (queryBit p)))

/-- Pending prefixes and completed ordered outcomes at a residual state. -/
noncomputable def Table.observations (t : Table K m) (s : State K) : Set (Except Bool Result × Word) :=
  (iter t.step s).outcomes

/-- A completed exchange either returns the exact ordered outcome or
continues with another residual state. -/
noncomputable def Table.after (t : Table K m) : Result ⊕ State K → Set (Except Bool Result × Word)
  | .inl out => {(.ok out, 1)}
  | .inr s => t.observations s

/-- The matched pair is a pair of residual states. Their retained Bits
can differ as long as the visible queries and all four actions match. -/
structure Bisimulation {L : Nat} (t : Table K m) (u : Table L m)
    (R : State K → State L → Prop) : Prop where
  opcode : ∀ s v, R s v → t.label s.1 = u.label v.1
  query : ∀ s v, R s v → t.query s.1 s.2 = u.query v.1 v.2
  reply : ∀ s v, R s v → ∀ tag pl,
    Sum.LiftRel Eq R (follow (t.action s.1 s.2 tag pl)) (follow (u.action v.1 v.2 tag pl))


end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
