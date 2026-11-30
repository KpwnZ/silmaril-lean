module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Borrow
open Iris Iris.BI Iris.Std
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem freeable_sz_split (n a b : Nat) (l : Location) :
    freeableSize (GF := GF) n (a + b) l ⊣⊢
      freeableSize n a l ∗ freeableSize n b (l.shift a) := by
  cases a with
  | zero =>
    have zero : l.shift 0 = l := by cases l; simp [Location.shift]
    simp only [Nat.zero_add, Int.ofNat_zero, zero]
    change freeableSize n b l ⊣⊢ True ∗ freeableSize n b l
    exact ⟨by iintro H; iframe H, by iintro ⟨_, H⟩; iexact H⟩
  | succ a =>
    cases b with
    | zero =>
      change freeableSize n (a + 1) l ⊣⊢ freeableSize n (a + 1) l ∗ True
      exact ⟨by iintro H; iframe H, by iintro ⟨H, _⟩; iexact H⟩
    | succ b =>
      cases n with
      | zero =>
        change (iprop(False) : IProp GF) ⊣⊢ False ∗ False
        exact ⟨by iintro ⟨⟩, by iintro ⟨⟨⟩, _⟩⟩
      | succ n =>
        let q (s : Nat) : Qp := ⟨(↑(s + 1) : Rat) / ↑(n + 1),
          Rat.div_pos (by exact_mod_cast Nat.succ_pos s) (by exact_mod_cast Nat.succ_pos n)⟩
        change freeable l (q (a + 1 + b)) (a + 1 + (b + 1)) ⊣⊢
          freeable l (q a) (a + 1) ∗ freeable (l.shift (a + 1 : Nat)) (q b) (b + 1)
        have fractions : q (a + 1 + b) = q a + q b := by
          apply Subtype.ext
          change (↑(a + 1 + (b + 1)) : Rat) / ↑(n + 1) =
            ↑(a + 1) / ↑(n + 1) + ↑(b + 1) / ↑(n + 1)
          rw [Rat.natCast_add, Rat.div_def, Rat.div_def (↑(a + 1)), Rat.div_def (↑(b + 1)),
            Rat.add_mul]
        rw [fractions]
        exact freeable_append l (q a) (q b) (a + 1) (b + 1)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow
