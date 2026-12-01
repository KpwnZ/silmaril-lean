module

public import Silmaril.Machine.Page.Defs
import Silmaril.Proofs.Machine.Page.Basic

/-! # Compressed kernel pages: theorem header

Public theorems re-exported from `Silmaril.Proofs.Machine.Page.Basic`.
See that file for proofs. See `Silmaril.Machine.Page.Defs` for the type,
constructors, and operations.

## Read laws

* `read_uniform` — `uniform b` reads `b` at every index.
* `read_mkBranch_left` — reading `mkBranch l r` with `i < 2^h` reads from `l`.
* `read_mkBranch_right` — reading `mkBranch l r` with `2^h ≤ i` reads from `r`.

## Update (read-after-write) laws

* `read_update_eq` — after `update p i v`, reading byte `i` returns `v`.
* `read_update_ne` — after `update p i v`, reading byte `j ≠ i` is unchanged.

## Logical-operation laws

* `read_not` — NOT flips every byte pointwise.
* `read_xor` — XOR is pointwise.
* `read_and` — AND is pointwise.
* `read_or`  — OR  is pointwise.

## Decompose / recompose

* `compose_read` — decomposing and recomposing is a semantic identity.
-/

@[expose] public section

namespace Silmaril.Machine.Page

open Silmaril.Proofs.Machine.Page

/-! ### Read laws -/

/-- `uniform b` reads `b` at every index. -/
theorem read_uniform {h : Nat} (b : UInt8) (i : Nat) :
    (Page.uniform b : Page h).read i = b :=
  Silmaril.Proofs.Machine.Page.read_uniform b i

/-- Reading `mkBranch l r` with index `i < 2^h` reads from the left half `l`. -/
theorem read_mkBranch_left {h : Nat} (l r : Page h) (i : Nat) (hi : i < 2 ^ h) :
    (Page.mkBranch l r).read i = l.read i :=
  Silmaril.Proofs.Machine.Page.read_mkBranch_left l r i hi

/-- Reading `mkBranch l r` with index `2^h ≤ i` reads from the right half `r`. -/
theorem read_mkBranch_right {h : Nat} (l r : Page h) (i : Nat) (hge : 2 ^ h ≤ i) :
    (Page.mkBranch l r).read i = r.read (i - 2 ^ h) :=
  Silmaril.Proofs.Machine.Page.read_mkBranch_right l r i hge

/-! ### Update laws -/

/-- After updating byte `i` to `v`, reading byte `i` returns `v`. -/
theorem read_update_eq {h : Nat} (p : Page h) (i : Nat) (hi : i < 2 ^ h) (v : UInt8) :
    (p.update i v).read i = v :=
  Silmaril.Proofs.Machine.Page.read_update_eq p i hi v

/-- After updating byte `i`, reading a different in-bounds byte `j` is unchanged. -/
theorem read_update_ne {h : Nat} (p : Page h) (i j : Nat)
    (hi : i < 2 ^ h) (hj : j < 2 ^ h) (hij : i ≠ j) (v : UInt8) :
    (p.update i v).read j = p.read j :=
  Silmaril.Proofs.Machine.Page.read_update_ne p i j hi hj hij v

/-! ### Logical-operation laws -/

/-- NOT flips every byte pointwise. -/
theorem read_not {h : Nat} (p : Page h) (i : Nat) :
    p.not.read i = ~~~(p.read i) :=
  Silmaril.Proofs.Machine.Page.read_not p i

/-- XOR is pointwise. -/
theorem read_xor {h : Nat} (p q : Page h) (i : Nat) :
    (Page.xor p q).read i = p.read i ^^^ q.read i :=
  Silmaril.Proofs.Machine.Page.read_xor p q i

/-- AND is pointwise. -/
theorem read_and {h : Nat} (p q : Page h) (i : Nat) :
    (Page.and p q).read i = p.read i &&& q.read i :=
  Silmaril.Proofs.Machine.Page.read_and p q i

/-- OR is pointwise. -/
theorem read_or {h : Nat} (p q : Page h) (i : Nat) :
    (Page.or p q).read i = p.read i ||| q.read i :=
  Silmaril.Proofs.Machine.Page.read_or p q i

/-! ### Decompose / recompose -/

/-- Left extraction reads as the left half. -/
theorem read_left {h : Nat} (p : Page (h + 1)) (i : Nat) (hi : i < 2 ^ h) :
    p.left.read i = p.read i :=
  Silmaril.Proofs.Machine.Page.read_left p i hi

/-- Right extraction reads as the right half. -/
theorem read_right {h : Nat} (p : Page (h + 1)) (i : Nat) (hge : 2 ^ h ≤ i) :
    p.right.read (i - 2 ^ h) = p.read i :=
  Silmaril.Proofs.Machine.Page.read_right p i hge

/-- Decomposing and recomposing a page is a semantic identity: every byte is
preserved. Structural equality does not hold when a `branch (uniform b) (uniform b)`
normalises to `uniform b`. The bound `hi` is not needed in the proof but is part of
the type signature for documentation. -/
theorem compose_read {h : Nat} (p : Page (h + 1)) (i : Nat) (hi : i < 2 ^ (h + 1)) :
    (Page.compose p.left p.right).read i = p.read i :=
  Silmaril.Proofs.Machine.Page.compose_read p i hi

end Silmaril.Machine.Page
