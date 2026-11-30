module

public import Mathlib.Data.Multiset.Basic
public import Mathlib.Order.CompleteLatticeIntervals
public import Silmaril.Semantics.FunctionBag.Defs

/-! Collection linking over a fixed object type. Lists specify a right-associated
schedule. Multisets and sets existentially hide the choice of schedule. -/

@[expose] public section
namespace Silmaril.Semantics.FunctionBag.LinkCollection

universe u

/-- Two inputs and one output, ordered by inclusion of admitted triples. -/
abbrev BinaryLink (A : Type u) := SetRel (A × A) A

variable {A : Type u}

/-- Relational reassociation compares the possible outcomes of two schedules. -/
def Associative (link : BinaryLink A) : Prop :=
  ∀ a b c out,
    (∃ ab, ((a, b), ab) ∈ link ∧ ((ab, c), out) ∈ link) ↔
    (∃ bc, ((b, c), bc) ∈ link ∧ ((a, bc), out) ∈ link)

def Commutative (link : BinaryLink A) : Prop :=
  ∀ a b out, ((a, b), out) ∈ link ↔ ((b, a), out) ∈ link

/-- Linking two copies admits exactly the unchanged object. -/
def Idempotent (link : BinaryLink A) : Prop :=
  ∀ a out, ((a, a), out) ∈ link ↔ out = a

/-- Right-associated fold with a singleton as its own result. The empty list
admits no outcome, so the fold requires no choice of link unit. -/
def listFold (link : BinaryLink A) : List A → Set A
  | [] => ∅
  | [a] => {a}
  | a :: b :: rest => {out | ∃ tail ∈ listFold link (b :: rest), ((a, tail), out) ∈ link}

abbrev listLink (link : BinaryLink A) : SetRel (List A) A :=
  {p | p.2 ∈ listFold link p.1}

/-- Hide order by accepting an outcome from any representative of the multiset. -/
def multisetLink (link : BinaryLink A) : SetRel (Multiset A) A :=
  {p | ∃ xs : List A, (xs : Multiset A) = p.1 ∧ (xs, p.2) ∈ listLink link}

/-- Hide multiplicity as well as order by accepting any multiset of the given
support. Infinite supports and the empty support admit no finite link outcome. -/
def supportLink (link : BinaryLink A) : SetRel (Set A) A :=
  {p | ∃ bag : Multiset A, {a | a ∈ bag} = p.1 ∧ (bag, p.2) ∈ multisetLink link}

section FunctionBag

variable {ABI Effect Place Body Residual : Type}

/-- Keep the shape index with the payload so that each flattening result can
serve as the input to another link over the same body and residual types. -/
abbrev PackedBag (ABI Effect Body Residual : Type) :=
  Σ s : Shape ABI Effect, Bag s Body Residual

/-- Collect sibling bodies by member lookup, and residual rows in input order.
The valid combined shape used by `binaryLinkOf` gives disjoint member IDs. -/
def appendBags {s t : Shape ABI Effect} (left : Bag s Body Residual)
    (right : Bag t Body Residual) : Bag (s.append t) Body Residual where
  body := fun ⟨id, member⟩ =>
    if inLeft : id ∈ s.members then left.body ⟨id, inLeft⟩
    else right.body ⟨id, (List.mem_append.mp member).resolve_left inLeft⟩
  residual := left.residual ++ right.residual

/-- Witness proposals at the appended cut of each ordered pair of inputs. -/
abbrev Proposals (policy : LinkPolicy ABI Effect Place) (Body Residual : Type) :=
  ∀ left right : PackedBag ABI Effect Body Residual, LinkRel (left.1.append right.1) policy

/-- Project admitted witnessed links to their input/output graph. The combined
cut must be valid. Outputs use the landed `LinkWitness.flattenBag` operation. -/
def binaryLinkOf [DecidableEq ABI] [DecidableEq Effect] {policy : LinkPolicy ABI Effect Place}
    (proposals : Proposals policy Body Residual) : BinaryLink (PackedBag ABI Effect Body Residual) :=
  {p |
    let ((left, right), out) := p
    (left.1.append right.1).Valid ∧
      ∃ w ∈ proposals left right,
        out = ⟨w.flatten, w.flattenBag (appendBags left.2 right.2)⟩}

/-- Admit every witness at a valid combined cut. -/
def binaryLink [DecidableEq ABI] [DecidableEq Effect] (policy : LinkPolicy ABI Effect Place) :
    BinaryLink (PackedBag ABI Effect Body Residual) :=
  binaryLinkOf (⊤ : Proposals policy Body Residual)

/-- The complete lattice of output relations contained in the witnessed graph.
Subrelations can select arbitrary triples that already have a witness. -/
abbrev AdmissibleLinks [DecidableEq ABI] [DecidableEq Effect]
    (policy : LinkPolicy ABI Effect Place) (Body Residual : Type) :=
  Set.Iic (binaryLink policy : BinaryLink (PackedBag ABI Effect Body Residual))

end FunctionBag
end Silmaril.Semantics.FunctionBag.LinkCollection
