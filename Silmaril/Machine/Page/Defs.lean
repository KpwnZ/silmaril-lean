module

public import Silmaril.Prelude.Defs

/-! # Compressed kernel pages (`Silmaril.Machine.Page`)

`Page h` is a height-indexed binary tree representing `2^h` bytes, designed for
space-efficient in-memory representation of kernel pages.

## Representation

* `Page.uniform b` stores every byte of the page as the value `b` with one
  constructor: a zero page of any size takes O(1) space; `NOT` of a uniform page
  stays uniform.
* `Page.branch left right` stores the left and right halves separately; valid at
  height `h + 1`, each half a `Page h` (representing `2^h` bytes).

The smart constructor `Page.mkBranch` collapses a branch of two identical
uniforms back to a uniform, maintaining the invariant that equal-uniform
siblings never appear together.

## Read / update

* **`Page.read p i`** returns byte at Nat index `i` (meaningful when `i < 2^h`).
  `Page.readFin` is the public `Fin (2^h)`-indexed form.
* **`Page.update p i v`** returns a new page with byte `i` set to `v`.
  Copy-on-write: a uniform page is split into two uniform halves before updating
  one side. The returned tree is normalised (smart constructor on the way back).

## Logical operations

`Page.xor`, `Page.and`, `Page.or`, `Page.not` traverse only stored nodes,
never the virtual `2^h` bytes. `uniform` absorbs the other operand, keeping the
result compressed when possible.

## Standard page sizes

| Alias      | Height | Bytes          |
|------------|--------|----------------|
| `Page512`  | 9      | 512            |
| `Page1K`   | 10     | 1,024          |
| `Page2K`   | 11     | 2,048          |
| `Page4K`   | 12     | 4,096          |
| `Page64K`  | 16     | 65,536         |
| `Page1M`   | 20     | 1,048,576      |
| `Page1G`   | 30     | 1,073,741,824  |

## Decompose / recompose

`Page.left` and `Page.right` extract the two halves of a `Page (h + 1)` as
`Page h` trees (a uniform page yields equal uniform halves). `Page.compose`
(= `mkBranch`) reassembles them, preserving compression. The semantic roundtrip
is `(compose p.left p.right).read i = p.read i` for all `i < 2^(h+1)`.

## Note on the `PageLike` interface

This module is standalone. When task 5a3d1761's `PageLike` interface lands, the
integration seam is a `PageLike` instance for each concrete alias type.
-/

@[expose] public section

namespace Silmaril.Machine.Page

/-! ## Core type -/

/-- A height-`h` page representing `2^h` bytes.
- `uniform b` compresses all `2^h` bytes to the single value `b`.
- `branch left right` splits the page into two halves, each a `Page h`. -/
inductive Page : Nat → Type where
  /-- All `2^h` bytes equal `b`. Valid at any height. -/
  | uniform {h : Nat} (b : UInt8) : Page h
  /-- Two halves, each a `Page h`; together a `Page (h + 1)`. -/
  | branch {h : Nat} (left right : Page h) : Page (h + 1)
  deriving Inhabited

/-! ## Smart constructor -/

/-- Build a `Page (h + 1)` from two halves. Collapses two identical uniform
halves into a single uniform (the normalization rule). -/
def Page.mkBranch {h : Nat} (l r : Page h) : Page (h + 1) :=
  match l, r with
  | .uniform bl, .uniform br => if bl == br then .uniform bl else .branch l r
  | _, _ => .branch l r

/-! ## Read -/

/-- Byte at Nat index `i` (meaningful when `i < 2^h`; out-of-range reads are
unspecified but total). -/
def Page.read : {h : Nat} → Page h → Nat → UInt8
  | _, .uniform b, _ => b
  | h + 1, .branch l r, i =>
    if i < 2 ^ h then l.read i else r.read (i - 2 ^ h)

/-- Public `Fin`-indexed read. -/
def Page.readFin {h : Nat} (p : Page h) (i : Fin (2 ^ h)) : UInt8 :=
  p.read i.val

/-! ## Update (copy-on-write) -/

/-- Set byte `i` to `v`. Copies only the path from root to the updated leaf,
splitting uniform nodes lazily. Returns a normalised page. -/
def Page.update : {h : Nat} → Page h → Nat → UInt8 → Page h
  | 0, _, _, v => .uniform v
  | h + 1, .uniform b, i, v =>
    if i < 2 ^ h
      then Page.mkBranch ((.uniform b : Page h).update i v) (.uniform b)
      else Page.mkBranch (.uniform b) ((.uniform b : Page h).update (i - 2 ^ h) v)
  | h + 1, .branch l r, i, v =>
    if i < 2 ^ h
      then Page.mkBranch (l.update i v) r
      else Page.mkBranch l (r.update (i - 2 ^ h) v)

/-- Public `Fin`-indexed update. -/
def Page.updateFin {h : Nat} (p : Page h) (i : Fin (2 ^ h)) (v : UInt8) : Page h :=
  p.update i.val v

/-! ## Logical operations (no eager traversal) -/

/-- Bitwise NOT: flips every byte. Preserves uniform compression.
Uses `mkBranch` on `branch` pages to restore normalization after recursion
(e.g. NOT(branch (uniform b) (uniform b)) folds back to uniform (~~~b)). -/
def Page.not : {h : Nat} → Page h → Page h
  | _, .uniform b => .uniform (~~~b)
  | h + 1, .branch l r => Page.mkBranch l.not r.not

/-- Bitwise XOR of two pages. Uniform × Uniform compresses immediately;
mixed cases use `mkBranch` to re-normalise after recursion. -/
def Page.xor : {h : Nat} → Page h → Page h → Page h
  | _, .uniform a, .uniform b => .uniform (a ^^^ b)
  | h + 1, .uniform a, .branch l r =>
      Page.mkBranch (Page.xor (.uniform a) l) (Page.xor (.uniform a) r)
  | h + 1, .branch l r, .uniform b =>
      Page.mkBranch (Page.xor l (.uniform b)) (Page.xor r (.uniform b))
  | h + 1, .branch l r, .branch l' r' =>
      Page.mkBranch (Page.xor l l') (Page.xor r r')

/-- Bitwise AND of two pages. -/
def Page.and : {h : Nat} → Page h → Page h → Page h
  | _, .uniform a, .uniform b => .uniform (a &&& b)
  | h + 1, .uniform a, .branch l r =>
      Page.mkBranch (Page.and (.uniform a) l) (Page.and (.uniform a) r)
  | h + 1, .branch l r, .uniform b =>
      Page.mkBranch (Page.and l (.uniform b)) (Page.and r (.uniform b))
  | h + 1, .branch l r, .branch l' r' =>
      Page.mkBranch (Page.and l l') (Page.and r r')

/-- Bitwise OR of two pages. -/
def Page.or : {h : Nat} → Page h → Page h → Page h
  | _, .uniform a, .uniform b => .uniform (a ||| b)
  | h + 1, .uniform a, .branch l r =>
      Page.mkBranch (Page.or (.uniform a) l) (Page.or (.uniform a) r)
  | h + 1, .branch l r, .uniform b =>
      Page.mkBranch (Page.or l (.uniform b)) (Page.or r (.uniform b))
  | h + 1, .branch l r, .branch l' r' =>
      Page.mkBranch (Page.or l l') (Page.or r r')

/-! ## Operator instances on concrete page sizes

Instances are provided only for the named page sizes, not as a blanket
`instance {h}` on all heights, to avoid polluting the global instance table.
-/

section Instances

/-- Zero page (all bytes 0). -/
def Page.zero {h : Nat} : Page h := .uniform 0

/-- Zero-out a page. -/
def Page.clear {h : Nat} (_ : Page h) : Page h := .zero

end Instances

/-! ## Standard page-size aliases -/

/-- 512-byte page (height 9). -/
abbrev Page512 := Page 9
/-- 1 KiB page (height 10). -/
abbrev Page1K  := Page 10
/-- 2 KiB page (height 11). -/
abbrev Page2K  := Page 11
/-- 4 KiB page (height 12, the most common kernel page size). -/
abbrev Page4K  := Page 12
/-- 64 KiB page (height 16). -/
abbrev Page64K := Page 16
/-- 1 MiB page (height 20). -/
abbrev Page1M  := Page 20
/-- 1 GiB region (height 30). -/
abbrev Page1G  := Page 30

/-- Zero constructor for `Page4K`, the default kernel page. -/
def Page4K.zero : Page4K := Page.zero

/-- Operator instances for `Page4K`. -/
instance : HXor Page4K Page4K Page4K where hXor := Page.xor
instance : HAnd Page4K Page4K Page4K where hAnd := Page.and
instance : HOr  Page4K Page4K Page4K where hOr  := Page.or
instance : Complement Page4K where complement := Page.not

/-- Operator instances for `Page1G` (supports logical ops on 1 GiB regions). -/
instance : HXor Page1G Page1G Page1G where hXor := Page.xor
instance : HAnd Page1G Page1G Page1G where hAnd := Page.and
instance : HOr  Page1G Page1G Page1G where hOr  := Page.or
instance : Complement Page1G where complement := Page.not

/-! ## Decompose and recompose -/

/-- Left half of a `Page (h + 1)` as a `Page h`. A uniform page yields a
uniform half (no splitting). -/
def Page.left : {h : Nat} → Page (h + 1) → Page h
  | _, .uniform b => .uniform b
  | _, .branch l _ => l

/-- Right half of a `Page (h + 1)` as a `Page h`. -/
def Page.right : {h : Nat} → Page (h + 1) → Page h
  | _, .uniform b => .uniform b
  | _, .branch _ r => r

/-- Recompose two halves. Uses `mkBranch` to restore normalization. -/
def Page.compose {h : Nat} (l r : Page h) : Page (h + 1) :=
  Page.mkBranch l r

end Silmaril.Machine.Page
