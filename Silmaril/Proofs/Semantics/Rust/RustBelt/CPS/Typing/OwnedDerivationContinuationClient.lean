module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ContinuationClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

theorem local_jump_derived : Body "return" ["return"] [] localJumpBody := by
  unfold localJumpBody
  apply Body.new (n := 2) (by decide)
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (by decide) rfl (.refl _)
  apply Body.letCont #v["arg"] #v[.whole (.initialized (.sum [.unit]))]
    (by decide) (by decide) (by simp)
  · simp [argumentContext]
    apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.delete (by decide) (.perm (List.Perm.swap _ _ _))
    apply Body.letpath (by decide) (.var (by decide)) (.perm (.refl _))
    apply Body.jumpLocal #v["passed"] (by simp) (by decide)
    simp [argumentContext]
    exact .cons (.perm (.refl _)) .nil

theorem two_argument_jump_derived : Body "return" ["return"] [] twoArgumentJumpBody := by
  unfold twoArgumentJumpBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.letCont #v["smallArg", "wideArg"] #v[.whole (.initialized (.sum [.unit])), .whole (.uninit 2)]
    (by decide) (by decide) (by simp)
  · simp [argumentContext]
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (List.Perm.swap _ _ _))
    apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.jumpLocal #v["source", "wide"] (by simp) (by decide)
    simp [argumentContext]
    exact .cons (.perm (List.Perm.swap _ _ _)) (.cons (.perm (.refl _)) .nil)

theorem zero_argument_jump_derived : Body "return" ["return"] [] zeroArgumentJumpBody := by
  unfold zeroArgumentJumpBody
  apply Body.letCont #v[] #v[] (by decide) (by decide) (by simp)
  · simp [argumentContext]
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.jumpLocal #v[] (by simp) (by decide)
    simpa [argumentContext] using ExtractInputs.nil

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
