module

public import Silmaril.Machine.PageData.Defs
public import Silmaril.Prelude.SparseTree.Defs

/-!
# Independent Leaf Specs: pointwise product specifications

An *independent leaf spec* describes a collection pointwise: each position carries
its own predicate, and the whole-collection spec is the product of those predicates.
This is strictly weaker than a general `PageSet` or `SlotSet`, which may impose
cross-position correlation.

## Generic framework

`specAbstract s i` extracts the per-position reachable set from `s : Set (Fin k → V)`.
`specProd P` concretises a family of per-position predicates into a whole-collection set.
They form a Galois connection under `⊆`:

    s ⊆ specProd (specAbstract s)        (overapproximation; always holds)
    specAbstract (specProd P) i ⊆ P i    (underapproximation of abstract; always holds)

Equality holds iff `s` is independent (`specProd (specAbstract s) = s ↔ Indep s`).
Recovery of `P` from `specAbstract (specProd P)` requires all `P i` to be nonempty.

## Empty and zero-position cases

- Zero positions (`k = 0`): `specProd P = Set.univ` for any `P` (vacuously true).
  In particular the empty exact set closes to the singleton `{Fin.elim0}`.
- Positive positions with an empty per-position spec: `specProd P = ∅`
  when some `P i = ∅`.

## Instances

- **Dense** (`V = PageVal n`): `specAbstract = proj`, `specProd ∘ specAbstract = indepClosure`.
- **Sparse** (`V = Option α`): slots may be vacant (`none`) or occupied (`some v`);
  past-extent positions are not legal leaf values and do not appear in a `SlotSet`.
- **Layout bridge**: `layoutToSlotSeq l k h` converts a `Layout α` with `l.extent = k`
  to a `SlotSeq α k` by reading `Layout.get` for each `Fin k` position.
-/

@[expose] public section

namespace Silmaril.Machine.PageData

universe u

/-! ### Generic pointwise specs -/

/-- A family of per-position specs over sequences of type `Fin k → V`. -/
abbrev PosSpec (V : Type u) (k : Nat) := (i : Fin k) → Set V

/-- The product concretisation: sequences where each position's value satisfies
    the per-position spec. -/
def specProd {V : Type u} {k : Nat} (P : PosSpec V k) : Set (Fin k → V) :=
  {seq | ∀ i, seq i ∈ P i}

/-- The pointwise abstraction: the set of values each position takes across all
    members of `s`. -/
def specAbstract {V : Type u} {k : Nat} (s : Set (Fin k → V)) : PosSpec V k :=
  fun i => {v | ∃ seq ∈ s, seq i = v}

/-! ### Dense PageSeq instantiation

The existing `proj` and `indepClosure` are the dense instantiations of
`specAbstract` and `specProd` for `V = PageVal n`. -/

/-- `specAbstract` and `proj` are definitionally equal for page sequences. -/
theorem specAbstract_eq_proj {n k : Nat} (s : PageSet n k) :
    specAbstract s = proj s := rfl

/-- `specProd ∘ specAbstract` and `indepClosure` are definitionally equal. -/
theorem specProd_specAbstract_eq_indepClosure {n k : Nat} (s : PageSet n k) :
    specProd (specAbstract s) = indepClosure s := rfl

/-! ### Sparse slot sequences -/

/-- A sparse slot sequence: position `i` holds `none` (vacant) or `some v` (occupied).
    The index type `Fin k` bounds legal positions; past-extent positions are excluded. -/
abbrev SlotSeq (α : Type u) (k : Nat) := Fin k → Option α

/-- A set of possible sparse slot sequences. -/
abbrev SlotSet (α : Type u) (k : Nat) := Set (SlotSeq α k)

/-- A per-position spec for sparse slot sequences. -/
abbrev SlotSpec (α : Type u) (k : Nat) := PosSpec (Option α) k

/-- The independence closure for a slot set: the product of per-slot reachable sets. -/
def slotIndepClosure {α : Type u} {k : Nat} (s : SlotSet α k) : SlotSet α k :=
  specProd (specAbstract s)

/-- A slot set is *independent* if it equals its own independence closure:
    any sequence obtainable by choosing slot values independently from the
    per-slot projections of `s` belongs to `s`. -/
def SlotIndep {α : Type u} {k : Nat} (s : SlotSet α k) : Prop :=
  ∀ seq, (∀ i, seq i ∈ specAbstract s i) → seq ∈ s

/-! ### Layout bridge

Converts a `Layout α` with a fixed logical extent `k` into a `SlotSeq α k`.
Positions within the extent become `none` (vacant) or `some v` (occupied);
the `pastEnd` state is excluded by the `Fin k` index type. -/

open Silmaril.Prelude (Layout) in
/-- Convert a `Layout α` with `l.extent = k` to a `SlotSeq α k`.
    Each slot position `i : Fin k` reads `l.get`, which never returns `pastEnd`
    because `i.val < l.extent` by construction. -/
def layoutToSlotSeq {α : Type u} (l : Silmaril.Prelude.Layout α) (k : Nat)
    (h : l.extent = k) : SlotSeq α k :=
  fun i => l.get ⟨i.val, h ▸ i.isLt⟩

end Silmaril.Machine.PageData
