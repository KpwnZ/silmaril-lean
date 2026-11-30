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
    simp [moveBoxSignature, FunctionSignature.slots, FunctionArgument.contents, argumentContext]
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
    · simp [moveBoxSignature, FunctionSignature.borrowLifetimes, FunctionArgument.lifetime]
    · simpa [moveBoxSignature, FunctionSignature.slots, FunctionArgument.contents, argumentContext] using
        (ExtractInputs.cons (.perm ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))) .nil :
          ExtractInputs _ [(.var "arg", .whole (.initialized (.sum [.unit])))] _)
    · apply Body.endLifetime
      apply Body.forgetFunction (p := .var "moveBox") (signature := moveBoxSignature) (.perm (.swap _ _ _))
      apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

theorem borrowed_call_derived : MainDerivation "return" borrowedCallBody := by
  intro parent
  unfold borrowedCallBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.newLifetime []
  intro child
  let sig := borrowedBoxSignature child
  apply Body.letFunction #v["input"] sig (by decide) (by decide) (by decide)
  · intro call
    simp [sig, borrowedBoxSignature, FunctionSignature.slots, FunctionArgument.contents, argumentContext]
    unfold borrowedBoxFunctionBody
    apply Body.unpackUnique (κ := child) (ty := .sum [.unit]) (by decide) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    have live : CallLifetime [(call, [])] child (sig.external call) :=
      .fromExternal (κ := call) (by
        simp [sig, borrowed_box_signature_external])
        (.fromParents List.mem_cons_self (by simp))
    apply Body.caseUnique (κ := child) (variants := [.unit]) [borrowedBoxReturn]
      (.var (by decide)) live (.perm (.refl _)) rfl
    intro i payload e lookup arm
    cases i with
    | zero =>
      cases Option.some.inj arm
      apply Body.releaseUnique (κ := child) (.perm (.refl _))
      unfold borrowedBoxReturn
      apply Body.new (n := 1) (by decide)
      apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
      exact Body.returnBox (by decide) (by decide) (.perm (.refl _))
    | succ i => simp at lookup
  · apply Body.new (n := 1) (by decide)
    apply Body.borrowBox (κ := child) (ty := .sum [.unit]) (.var (by decide))
      (.perm (List.perm_middle (l₁ := [(.var "argument", .whole (.uninit 1)),
        (.var "readBox", .function sig), (.var "frame", .whole (.uninit 2))]) (l₂ := [])))
    apply Body.packUnique (κ := child) (ty := .sum [.unit]) (by decide) (by decide)
      ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
    apply Body.letCall
      (rest := [(.var "owner", .blockedBox child (.sum [.unit])), (.var "readBox", .function sig),
        (.var "frame", .whole (.uninit 2))])
      sig #v["argument"] (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
    · intro κ member
      have found : κ = child ∨ κ = parent := by simpa using member
      rcases found with rfl | rfl
      · exact .fromParents List.mem_cons_self (by simp)
      · exact .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
    · simp [sig, borrowedBoxSignature, FunctionSignature.borrowLifetimes, FunctionArgument.lifetime]
    · simpa [sig, borrowedBoxSignature, FunctionSignature.slots, FunctionArgument.contents, argumentContext] using
        (ExtractInputs.cons (.perm (.refl _)) .nil :
          ExtractInputs _ [(.var "argument", .whole (.unique child (.sum [.unit])))] _)
    · apply Body.endLifetime
      simp [unblockContext, Slot.unblock]
      apply Body.forgetFunction (p := .var "readBox") (signature := sig)
        (.perm ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)))
      apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

theorem returned_borrow_derived : MainDerivation "return" returnedBorrowBody := by
  intro parent
  unfold returnedBorrowBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.newLifetime []
  intro child
  let sig := returnedBorrowSignature child
  apply Body.letFunction #v["input"] sig (by decide) (by decide) (by decide)
  · intro call
    simp [sig, returnedBorrowSignature, FunctionSignature.slots, FunctionArgument.contents, argumentContext]
    unfold returnedBorrowFunctionBody
    apply Body.unpackUnique (κ := child) (ty := .sum [.unit]) (by decide) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    apply Body.new (n := 1) (by decide)
    apply Body.packUnique (κ := child) (ty := .sum [.unit]) (by decide) (by decide) (.refl _)
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))
  · apply Body.new (n := 1) (by decide)
    apply Body.borrowBox (κ := child) (ty := .sum [.unit]) (.var (by decide))
      (.perm (List.perm_middle (l₁ := [(.var "argument", .whole (.uninit 1)),
        (.var "roundTrip", .function sig), (.var "frame", .whole (.uninit 2))]) (l₂ := [])))
    apply Body.packUnique (κ := child) (ty := .sum [.unit]) (by decide) (by decide)
      ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
    apply Body.letCall
      (rest := [(.var "owner", .blockedBox child (.sum [.unit])), (.var "roundTrip", .function sig),
        (.var "frame", .whole (.uninit 2))])
      sig #v["argument"] (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
    · intro κ member
      have found : κ = child ∨ κ = parent := by simpa using member
      rcases found with rfl | rfl
      · exact .fromParents List.mem_cons_self (by simp)
      · exact .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
    · simp [sig, returnedBorrowSignature, FunctionSignature.borrowLifetimes, FunctionArgument.lifetime]
    · simpa [sig, returnedBorrowSignature, FunctionSignature.slots, FunctionArgument.contents, argumentContext] using
        (ExtractInputs.cons (.perm (.refl _)) .nil :
          ExtractInputs _ [(.var "argument", .whole (.unique child (.sum [.unit])))] _)
    · apply Body.unpackUnique (κ := child) (ty := .sum [.unit]) (by decide) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
      apply Body.caseUnique (κ := child) (variants := [.unit]) [returnedBorrowCleanup]
        (.var (by decide)) (.fromParents List.mem_cons_self (by simp)) (.perm (.refl _)) rfl
      intro i payload e lookup arm
      cases i with
      | zero =>
        cases Option.some.inj arm
        apply Body.releaseUnique (κ := child) (.perm (.refl _))
        unfold returnedBorrowCleanup
        apply Body.endLifetime
        simp [unblockContext, Slot.unblock]
        apply Body.forgetFunction (p := .var "roundTrip") (signature := sig) (.perm (.swap _ _ _))
        apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
        apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
        apply Body.new (n := 0) (by decide)
        exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
      | succ i => simp at lookup

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
