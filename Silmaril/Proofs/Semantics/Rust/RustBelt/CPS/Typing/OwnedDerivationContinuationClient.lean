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
  apply Body.letCont (slot := .whole (.initialized (.sum [.unit]))) (by decide) (by decide) (by decide)
  · apply Body.delete (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.delete (by decide) (.perm (List.Perm.swap _ _ _))
    apply Body.letpath (by decide) (.var (by decide)) (.perm (.refl _))
    exact Body.jumpLocal (by decide) (by decide) (.perm (.refl _))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
