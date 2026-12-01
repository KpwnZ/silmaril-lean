module

public import Silmaril.Prelude.Tokens.Dual.Defs
import Silmaril.Proofs.Prelude.Tokens.Dual
import Silmaril.Prelude.Tokens.Thms

/-! # Public API for `KDTokens`

Re-exports theorems from the proof module and defines the proof-requiring
operations `KDTokens.ofList` and `KDTokens.push`.

**Byte-index law** (`getByByte?_eq`): `ts.getByByte? offset` equals the
pure-list `listGetByByte? ts.toList offset`, which scans left-to-right
decrementing the offset by each token's width and returns the first
positive-width token whose remaining offset is strictly less than its width. -/

@[expose] public section
namespace Silmaril

open Silmaril.Proofs.Prelude.Tokens.Dual

universe u
variable {τ : Type u}

namespace KDTree

theorem toList_push (tree : KDTree τ) (v : τ) (w : Nat) :
    (tree.push v w).toList = tree.toList ++ [(v, w)] :=
  Silmaril.Proofs.Prelude.Tokens.Dual.toList_push tree v w

theorem toList_ofList (items : List (τ × Nat)) : (ofList items).toList = items :=
  Silmaril.Proofs.Prelude.Tokens.Dual.toList_ofList items

theorem ofList_append (items : List (τ × Nat)) (v : τ) (w : Nat) :
    ofList (items ++ [(v, w)]) = (ofList items).push v w :=
  Silmaril.Proofs.Prelude.Tokens.Dual.ofList_append items v w

theorem canonical_ofList (items : List (τ × Nat)) : (ofList items).Canonical :=
  Silmaril.Proofs.Prelude.Tokens.Dual.canonical_ofList items

theorem canonical_push {tree : KDTree τ} (h : tree.Canonical) (v : τ) (w : Nat) :
    (tree.push v w).Canonical :=
  Silmaril.Proofs.Prelude.Tokens.Dual.canonical_push h v w

theorem canonical_wc {tree : KDTree τ} (h : tree.Canonical) : tree.WellCounted :=
  Silmaril.Proofs.Prelude.Tokens.Dual.canonical_wc h

theorem tokenCount_eq {tree : KDTree τ} (h : tree.Canonical) :
    tree.tokenCount = tree.toList.length :=
  tokenCount_eq_of_wc (canonical_wc h)

theorem byteSpan_eq {tree : KDTree τ} (h : tree.Canonical) :
    tree.byteSpan = (tree.toList.map (·.2)).sum :=
  byteSpan_eq_of_wc (canonical_wc h)

theorem getByToken?_eq {tree : KDTree τ} (h : tree.Canonical) (i : Nat) :
    tree.getByToken? i = tree.toList[i]? :=
  getByToken?_eq_of_wc (canonical_wc h) i

/-- **Byte-index law**: `getByByte?` equals `listGetByByte?` on the denotation. -/
theorem getByByte?_eq {tree : KDTree τ} (h : tree.Canonical) (offset : Nat) :
    tree.getByByte? offset = KDTokens.listGetByByte? tree.toList offset :=
  getByByte?_eq_of_wc (canonical_wc h) offset

theorem eq_of_toList_eq {a b : KDTree τ} (ha : a.Canonical) (hb : b.Canonical)
    (h : a.toList = b.toList) : a = b :=
  ha.trans ((congrArg ofList h).trans hb.symm)

end KDTree

namespace KDTokens

/-- Build from a list of (value, width) pairs. -/
def ofList (items : List (τ × Nat)) : KDTokens τ :=
  ⟨KDTree.ofList items, KDTree.canonical_ofList items⟩

/-- Insert a (value, width) pair at the right end. -/
def push (ts : KDTokens τ) (v : τ) (w : Nat) : KDTokens τ :=
  ⟨ts.val.push v w, KDTree.canonical_push ts.property v w⟩

/-- Lift from token-only: provide an explicit width function. -/
def ofKTokens (source : Silmaril.KTokens τ) (width : τ → Nat) : KDTokens τ :=
  ofList (source.toList.map fun v => (v, width v))

theorem ext {a b : KDTokens τ} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

theorem eq_of_toList_eq {a b : KDTokens τ} (h : a.toList = b.toList) : a = b :=
  ext (KDTree.eq_of_toList_eq a.property b.property h)

@[simp] theorem toList_ofList (items : List (τ × Nat)) :
    (ofList items).toList = items :=
  KDTree.toList_ofList items

@[simp] theorem toList_empty : (empty : KDTokens τ).toList = [] := rfl

@[simp] theorem toList_push (ts : KDTokens τ) (v : τ) (w : Nat) :
    (ts.push v w).toList = ts.toList ++ [(v, w)] :=
  KDTree.toList_push ts.val v w

@[simp] theorem ofList_toList (ts : KDTokens τ) : ofList ts.toList = ts :=
  eq_of_toList_eq (toList_ofList _)

/-- The cached token count equals the list length. -/
theorem size_eq (ts : KDTokens τ) : ts.size = ts.toList.length :=
  KDTree.tokenCount_eq ts.property

/-- The cached byte span equals the sum of widths. -/
theorem byteSpan_eq (ts : KDTokens τ) : ts.byteSpan = (ts.toList.map (·.2)).sum :=
  KDTree.byteSpan_eq ts.property

/-- Token-index lookup agrees with `toList`. -/
theorem getByToken?_eq (ts : KDTokens τ) (i : Nat) :
    ts.getByToken? i = ts.toList[i]? :=
  KDTree.getByToken?_eq ts.property i

/-- **Byte-index law**: byte-offset lookup agrees with `listGetByByte?` on the
denotation.  Zero-width tokens are transparent; positive-width tokens are
returned when the offset falls strictly inside their span. -/
theorem getByByte?_eq (ts : KDTokens τ) (offset : Nat) :
    ts.getByByte? offset = listGetByByte? ts.toList offset :=
  KDTree.getByByte?_eq ts.property offset

end KDTokens

end Silmaril
