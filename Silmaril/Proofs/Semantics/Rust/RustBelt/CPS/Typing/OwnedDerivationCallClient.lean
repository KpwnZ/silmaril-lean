module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

theorem ordinary_call_derived : MainDerivation "return" ordinaryCallBody := by
  intro parent
  unfold ordinaryCallBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.letFunction #v["input"] moveBoxSignature (by decide) (by decide) (by decide)
  · intro κ
    simp [moveBoxSignature, FunctionSignature.slots, argumentContext]
    unfold moveBoxFunctionBody
    apply Body.new (n := 1) (by decide)
    apply Body.move (dst := "moved") (src := "input") (ty := .initialized (.sum [.unit]))
      (by decide) (by decide) (.refl _)
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))
  · apply Body.newLifetime [parent]
    intro child
    apply Body.letCall
      (rest := [(.var "moveBox", .function moveBoxSignature), (.var "frame", .whole (.uninit 2))])
      moveBoxSignature #v["arg"] (by decide) (by decide) (by decide)
      (by simp) (by simp) List.mem_cons_self
    · intro κ mem
      have parentLive : CallLifetime [(child, [parent]), (parent, [])] parent :=
        .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
      have entries : κ = child ∨ κ = parent := by simpa using mem
      rcases entries with rfl | rfl
      · apply CallLifetime.fromParents List.mem_cons_self
        intro lifetime member
        cases List.mem_singleton.mp member
        exact parentLive
      · exact parentLive
    · simpa [moveBoxSignature, FunctionSignature.slots, argumentContext] using
        (ExtractInputs.cons (.perm ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))) .nil :
          ExtractInputs _ [(.var "arg", .whole (.initialized (.sum [.unit])))] _)
    · apply Body.endLifetime
      apply Body.forgetFunction (p := .var "moveBox") (signature := moveBoxSignature) (.perm (.swap _ _ _))
      apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
