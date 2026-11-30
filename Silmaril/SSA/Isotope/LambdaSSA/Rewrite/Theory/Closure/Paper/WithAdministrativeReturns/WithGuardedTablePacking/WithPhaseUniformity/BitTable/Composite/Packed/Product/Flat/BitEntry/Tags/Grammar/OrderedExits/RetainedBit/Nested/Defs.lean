module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Complete.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Retained-Bit rows with a second guarded request -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K m : Nat}

/-- The first reply tag selects either an immediate action or a second
request with the given opcode. The second query uses the incoming Bit
and first payload. The second reply action can also use the second
tag and payload. -/
structure Table (K m : Nat) where
  start : Fin (K+1)
  label : Fin (K+1) → Bool
  query : Fin (K+1) → Bool → Bool
  second : Fin (K+1) → Bool → Option Bool
  immediate : Fin (K+1) → Bool → Bool → Bool → OrderedExits.Leaf K m × Bool
  secondQuery : Fin (K+1) → Bool → Bool → Bool → Bool
  secondAction : Fin (K+1) → Bool → Bool → Bool → Bool → Bool → OrderedExits.Leaf K m × Bool

/-- After the outer arm has selected the original incoming Bit and tag,
the inner request has the first payload as its incoming Bit. -/
def Table.secondBody (t : Table K m) (i : Fin (K+1)) (q tag op : Bool) : RetainedBit.Table K m where
  start := i
  label _ := op
  query _ := t.secondQuery i q tag
  action _ := t.secondAction i q tag

def Table.arm (t : Table K m) (i : Fin (K+1)) (q tag : Bool) : Region Instr :=
  match t.second i tag with
  | none => payloadCase 0 (t.immediate i q tag)
  | some op => (t.secondBody i q tag op).block i

def Table.block (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  .case (.op (.ask (t.label i)) (queryTerm (t.query i)))
    (.case (.var 1) ((t.arm i false false).renameVars Nat.succ) ((t.arm i true false).renameVars Nat.succ))
    (.case (.var 1) ((t.arm i false true).renameVars Nat.succ) ((t.arm i true true).renameVars Nat.succ))

theorem Table.arm_typed (t : Table K m) (i : Fin (K+1)) (q tag : Bool) {Γ : VCtx (Ty Empty)} :
    ValueBranches (Bit :: Γ) (t.arm i q tag) (Bits (K+1) ++ Bits m) := by
  unfold arm
  split
  · exact payloadCase_typed (index := 0) rfl _
  · exact .case (.op (.case (.var (i := 0) rfl) (literal_value _).hasType (literal_value _).hasType))
      ((t.secondBody i q tag _).arm_typed i false) ((t.secondBody i q tag _).arm_typed i true)

theorem Table.block_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit,Bit] (t.block i) (Bits (K+1) ++ Bits m) :=
  .case (.op (.case (.var (i := 0) rfl) (literal_value _).hasType (literal_value _).hasType))
    (.case (.var (i := 1) rfl) ((t.arm_typed i false false).renameVars (SSA.Ren.wk [Bit,Bit,Bit] Ty.unit)) ((t.arm_typed i true false).renameVars (SSA.Ren.wk [Bit,Bit,Bit] Ty.unit)))
    (.case (.var (i := 1) rfl) ((t.arm_typed i false true).renameVars (SSA.Ren.wk [Bit,Bit,Bit] Ty.unit)) ((t.arm_typed i true true).renameVars (SSA.Ren.wk [Bit,Bit,Bit] Ty.unit)))

def Table.enter (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  .cfg (.br i.val (.var 0)) (K+1) t.block

def Table.source (t : Table K m) : Region Instr := t.enter t.start

theorem Table.enter_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit] (t.enter i) (Bits m) :=
  .cfg (fun _ => Bit) (.br (at_header i) (.var (i := 0) rfl)) t.block_typed

theorem Table.source_typed (t : Table K m) : ValueBranches [Bit] t.source (Bits m) :=
  t.enter_typed t.start

/-- The first portion of the residual graph numbers all second requests
by first tag, first payload, and the residual of the original header.
Unused slots remain unreachable. -/
abbrev rootSize (K : Nat) := K+1+K
abbrev payloadSize (K : Nat) := rootSize K+1+rootSize K
abbrev secondSize (K : Nat) := payloadSize K+1+payloadSize K
abbrev size (K : Nat) := secondSize K+1+rootSize K

def secondIndex (s : State K) (tag pl : Bool) : Fin (secondSize K+1) :=
  residualIndex (residualIndex (residualIndex s,pl),tag)

def secondState (j : Fin (secondSize K+1)) : State K × Bool × Bool :=
  let (p, tag) := residualState j
  let (s, pl) := residualState p
  (residualState s, tag, pl)

theorem secondState_index (s : State K) (tag pl : Bool) :
    secondState (secondIndex s tag pl) = (s,tag,pl) := by
  simp [secondState, secondIndex]

theorem secondIndex_state (j : Fin (secondSize K+1)) :
    secondIndex (secondState j).1 (secondState j).2.1 (secondState j).2.2 = j := by
  simp [secondState, secondIndex]

def midTag (j : Fin (secondSize K+1)) : Fin (size K+1) := j.castAdd (count K)
def rootTag (j : Fin (count K)) : Fin (size K+1) := j.natAdd (secondSize K+1)

def caseRow {A : Type} (mid : Fin (secondSize K+1) → A) (root : Fin (count K) → A)
    (i : Fin (size K+1)) : A :=
  ((finSumFinEquiv (m := secondSize K+1) (n := count K)).symm i).elim mid root

theorem caseRow_mid {A : Type} (mid : Fin (secondSize K+1) → A) (root : Fin (count K) → A)
    (i : Fin (secondSize K+1)) : caseRow mid root (midTag i) = mid i := by
  rw [caseRow, midTag, finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem caseRow_root {A : Type} (mid : Fin (secondSize K+1) → A) (root : Fin (count K) → A)
    (i : Fin (count K)) : caseRow mid root (rootTag i) = root i := by
  rw [caseRow, rootTag, finSumFinEquiv_symm_apply_natAdd]
  rfl

def route (a : OrderedExits.Leaf K m × Bool) : ResidualAction (size K) m :=
  match a.1 with
  | .jump j => .jump (rootTag (residualIndex (j,a.2)))
  | .exit e => .exit e a.2

def Table.rootAction (t : Table K m) (s : State K) (tag pl : Bool) : ResidualAction (size K) m :=
  match t.second s.1 tag with
  | none => route (t.immediate s.1 s.2 tag pl)
  | some _ => .jump (midTag (secondIndex s tag pl))

def Table.residual (t : Table K m) : ResidualGraph (size K) m where
  opcode := caseRow (K := K) (fun j =>
    let (s,tag,_) := secondState j
    (t.second s.1 tag).getD false) (fun j => t.label (residualState j).1)
  query := caseRow (K := K) (fun j =>
    let (s,tag,pl) := secondState j
    t.secondQuery s.1 s.2 tag pl) (fun j =>
    let s := residualState j
    t.query s.1 s.2)
  action j tag pl := caseRow (K := K) (fun k =>
    let (s,first,earlier) := secondState k
    route (t.secondAction s.1 s.2 first earlier tag pl))
    (fun k => t.rootAction (residualState k) tag pl) j

def rootEntry (i : Fin (K+1)) (q : Bool) : Fin (size K+1) := rootTag (residualIndex (i,q))

def Table.outlined (t : Table K m) (i : Fin (K+1)) : Region Instr :=
  t.residual.enter (rootEntry i)

theorem Table.outlined_typed (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit] (t.outlined i) (Bits m) :=
  t.residual.enter_typed (rootEntry i)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested
