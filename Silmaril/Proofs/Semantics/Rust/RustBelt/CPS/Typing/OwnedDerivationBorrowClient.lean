module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.BorrowClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

theorem borrowed_box_derived : MainDerivation "return" borrowedBoxBody := by
  intro parent
  unfold borrowedBoxBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.newLifetime []
  intro child
  apply Body.borrowBox (κ := child) (.var (by decide)) (.perm (List.Perm.swap _ _ _))
  apply Body.caseUnique (κ := child) (variants := [.unit]) [borrowedBoxCleanup]
    (.var (by decide)) List.mem_cons_self (.perm (.refl _)) rfl
  intro i payload e lookup arm
  cases i with
  | zero =>
    cases Option.some.inj arm
    apply Body.releaseUnique (κ := child) (.perm (.refl _))
    unfold borrowedBoxCleanup
    apply Body.endLifetime
    simp [unblockContext, Slot.unblock]
    apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  | succ i => simp at lookup

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
