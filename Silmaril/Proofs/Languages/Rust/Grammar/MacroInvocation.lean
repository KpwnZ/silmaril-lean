module

public import Silmaril.Languages.Rust.Grammar.MacroInvocation.Defs
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import Silmaril.Languages.Rust.Grammar.SimplePath.Thms

public section

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

theorem parseBareMacroInvocationPrefix_sound {eofByte : Nat} {trees rest : List TokenTree}
    {invocation : MacroInvocation}
    (h : parseBareMacroInvocationPrefix eofByte trees = .ok (invocation, rest)) :
    BareMacroInvocationPrefix trees invocation rest := by
  unfold parseBareMacroInvocationPrefix at h
  cases pathResult : parseSimplePathPrefix eofByte trees with
  | error => simp [pathResult, bind, Except.bind] at h
  | ok result =>
    obtain ⟨path, afterPath⟩ := result
    simp only [pathResult, bind, Except.bind, pure, Except.pure] at h
    split at h
    · contradiction
    · split at h
      · cases h
        exact .invocation (parseSimplePathPrefix_sound pathResult)
      · contradiction
    · contradiction

theorem parseBareMacroInvocationPrefix_complete {eofByte : Nat} {trees rest : List TokenTree}
    {invocation : MacroInvocation} (h : BareMacroInvocationPrefix trees invocation rest) :
    parseBareMacroInvocationPrefix eofByte trees = .ok (invocation, rest) := by
  cases h with
  | invocation writtenPath =>
    have pathResult := parseSimplePathPrefix_complete (eofByte := eofByte)
      (description := "simple path segment") writtenPath
    simp only [parseBareMacroInvocationPrefix, pathResult, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Rust.Grammar
