module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Defs
public import Iris.Algebra.Numbers
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell

open Iris Iris.BI Iris.Std Iris.OFE Lifetime
open Operational (Location)

open scoped PosCommMonoidLike

/-- The positive count in frozen `refcell_stR`, with addition and no core. -/
abbrev ReaderCount := DiscreteO { n : Nat // 0 < n }

instance : Add ReaderCount :=
  ⟨fun a b => ⟨⟨a.car.val + b.car.val, Nat.add_pos_left a.car.property _⟩⟩⟩

instance : _root_.Std.Associative (α := ReaderCount) (· + ·) :=
  ⟨fun a b c => by
    cases a
    cases b
    cases c
    simp only [HAdd.hAdd, Add.add, DiscreteO.mk.injEq, Subtype.mk.injEq]
    exact Nat.add_assoc ..⟩

instance : _root_.Std.Commutative (α := ReaderCount) (· + ·) :=
  ⟨fun a b => by
    cases a
    cases b
    simp only [HAdd.hAdd, Add.add, DiscreteO.mk.injEq, Subtype.mk.injEq]
    exact Nat.add_comm ..⟩

/-- Frozen optional agreed lifetime and either one writer or a fractional
positive reader count. The extra invalid sum tag has no valid authority. -/
abbrev RefCellState :=
  Option (Agree (DiscreteO Lft) × Csum (Excl Unit) (Qp × ReaderCount))

abbrev RefCellGhost := Auth RefCellState

def writingState (ν : Lft) : RefCellState :=
  some (toAgree (DiscreteO.mk ν), Csum.inl (Excl.excl ()))

def readingState (ν : Lft) (q : Qp) (n : ReaderCount) : RefCellState :=
  some (toAgree (DiscreteO.mk ν), Csum.inr (q, n))

def stateCount : RefCellState → Int
  | none => 0
  | some (_, .inr (_, n)) => n.car.val
  | some _ => -1

variable {GF : BundledGFunctors} [ElemG GF (constOF RefCellGhost)]
local bi (IProp GF)

def countAuthority (γ : GName) (s : RefCellState) : IProp GF :=
  iOwn (F := constOF RefCellGhost) γ (● s)

def writerFragment (γ : GName) (ν : Lft) : IProp GF :=
  iOwn (F := constOF RefCellGhost) γ (◯ writingState ν)

def readerFragment (γ : GName) (ν : Lft) (q : Qp) (n : ReaderCount) : IProp GF :=
  iOwn (F := constOF RefCellGhost) γ (◯ readingState ν q n)

variable [G : TypeG GF]

def refcellN : Namespace := lrustN .@ "refcell"
def refcellInvN : Namespace := refcellN .@ "inv"

/-- The count is at the base address and the owned cells begin one cell later. -/
noncomputable def refcellPayload (β : Lft) (tid : NaInvPoolName) (l : Location) (ty : Packed.PackedType GF) : IProp GF :=
  bor G.atomicName G.intersectionName β (ownedCells (l.shift 1) ty.own tid)

noncomputable def refcellRestore (β ν : Lft) (tid : NaInvPoolName) (l : Location)
    (ty : Packed.PackedType GF) : IProp GF :=
  iprop(lft_tok G.atomicName 1 ν ={↑lftN}[∅]▷=∗ refcellPayload β tid l ty)

noncomputable def refcellBranch (tid : NaInvPoolName) (l : Location) (β : Lft)
    (ty : Packed.PackedType GF) (s : RefCellState) : IProp GF :=
  match s with
  | none => refcellPayload β tid l ty
  | some (a, mode) =>
    iprop(∃ ν : Lft, ⌜a = toAgree (DiscreteO.mk ν)⌝ ∗ refcellRestore β ν tid l ty ∗
      (match mode with
       | .inl _ => True
       | .inr (q, _) => ty.shared (lft_intersect β ν) tid (l.shift 1) ∗
           ∃ r : Qp, ⌜q + r = 1⌝ ∗ lft_tok G.atomicName r ν
       | .invalid => False))

/-- The opened heap/authority invariant of frozen `refcell.v:34–50`.
The idle state retains the payload borrow. Active states retain the
one-step restoration at their agreed lifetime. -/
noncomputable def refcellInvariant (tid : NaInvPoolName) (l : Location) (γ : GName) (β : Lft)
    (ty : Packed.PackedType GF) : IProp GF :=
  iprop(∃ s : RefCellState, mapsto l 1 (.lit (.int (stateCount s))) ∗ countAuthority γ s ∗
    refcellBranch tid l β ty s)

/-- The two owned pointers of the frozen `RefMut` guard denote payload
and count. The guard carries the exclusive fragment and full fresh token. -/
noncomputable def refmutOwnership (α : Lft) (ty : Packed.PackedType GF) : Ownership GF
  | tid, [.lit (.loc value), .lit (.loc base)] =>
    iprop(∃ (ν : Lft) (γ : GName) (β : Lft) (original : Packed.PackedType GF),
      bor G.atomicName G.intersectionName (lft_intersect α ν) (ownedCells value ty.own tid) ∗
      lft_incl G.atomicName α β ∗
      naBorrow β tid refcellInvN (refcellInvariant tid base γ β original) ∗
      lft_tok G.atomicName 1 ν ∗ writerFragment γ ν)
  | _, _ => iprop(False)

/-- The idle branch after the count observed by the source is zero. -/
noncomputable def refcellIdle (tid : NaInvPoolName) (l : Location) (γ : GName) (β : Lft)
    (ty : Packed.PackedType GF) : IProp GF :=
  iprop(mapsto l 1 (.lit (.int 0)) ∗ countAuthority γ none ∗ refcellPayload β tid l ty)

/-- The resources placed in the two-cell `RefMut` after the count store.
The short borrow stays tied to the same backing RefCell and fresh lifetime. -/
noncomputable def exclusiveLoan (tid : NaInvPoolName) (l : Location) (γ : GName) (β ν : Lft)
    (ty : Packed.PackedType GF) : IProp GF :=
  iprop(refcellPayload (lft_intersect β ν) tid l ty ∗
    lft_tok G.atomicName 1 ν ∗ writerFragment γ ν)

/-- The count write in the successful arm of frozen `refcell_try_borrow_mut`. -/
def acquireCountStore (l : Location) : Expr :=
  .write .na1 (.lit (.loc l)) (.lit (.int (-1)))

/-- The actual read, zero test, and success store of
`refcell_try_borrow_mut`, with the two source continuations left open. -/
def acquireCountThen (l : Location) (success busy : Expr) : Expr :=
  .letIn (.named "n") (.read .na1 (.lit (.loc l)))
    (.case (.binOp .eq (.var "n") (.lit (.int 0))) [busy, .letIn .anon (acquireCountStore l) success])

/-- Frozen `refmut_drop` after loading its count pointer, up through the
lifetime-ending marker. The remaining code is supplied as the tail. -/
def releaseCountThen (l : Location) (tail : Expr) : Expr :=
  .letIn .anon (.write .na1 (.lit (.loc l)) (.lit (.int 0))) (.letIn .anon endLifetimeExpr tail)

/-- The checked count-path client stores true through the acquired loan
and releases it. The two continuations return a Boolean status. -/
def refcellBoolCycle (l : Location) : Expr :=
  acquireCountThen l
    (.letIn .anon (.write .na1 (.lit (.loc (l.shift 1))) (.lit (.int 1)))
      (releaseCountThen l (.lit (.int 1))))
    (.lit (.int 0))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.RefCell
