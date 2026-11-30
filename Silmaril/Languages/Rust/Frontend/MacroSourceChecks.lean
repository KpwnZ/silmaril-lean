module

meta import Lean.Elab.Tactic.Cbv
import Silmaril.Languages.Rust.Frontend.Macro.Thms
import all Silmaril.Languages.Rust.Frontend.Macro
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

/-! # Source macro correspondence and diagnostic checks -/

namespace Silmaril.Languages.Rust.Frontend

open Grammar

private def source := "/*é*/ ::r#go!([x]) /*尾*/"

private def invocation : MacroInvocation :=
  ⟨⟨7, 19⟩, ⟨⟨7, 13⟩, some ⟨7, 9⟩, ⟨⟨9, 13⟩, "r#go"⟩, []⟩, ⟨13, 14⟩,
    ⟨.paren, ⟨14, 15⟩, ⟨18, 19⟩,
      [.group .bracket ⟨15, 16⟩ ⟨17, 18⟩ [.leaf ⟨16, 17⟩ (.word "x")]]⟩⟩

private theorem parsed : parseMacroInvocation source = .ok invocation := by cbv

-- The invocation ends at byte 19. The raw spelling and EOF include the trailing comment.
example : ∃ raw stream, lex source = .ok raw ∧ group raw = .ok stream ∧
    BareMacroInvocationPrefix stream.trees invocation [] ∧
    String.join (raw.lexemes.map Lexeme.text) = source ∧
    Lexeme.SpansCover 0 27 raw.lexemes ∧ stream.eofByte = 27 ∧
    scanPhysicalDelimiters (raw.lexemes.map Lexeme.kind) [] = some [] := by
  obtain ⟨raw, stream, hlex, hgroup, written⟩ := parseMacroInvocation_iff.mp parsed
  obtain ⟨spelling, cover, _, _, eof, balanced⟩ := macroSourceStages_invariants hlex hgroup
  have size : source.utf8ByteSize = 27 := by cbv
  exact ⟨raw, stream, hlex, hgroup, written, spelling, size ▸ cover, eof.trans size, balanced⟩

-- A later lexical error wins over the unmatched close and the apparent invocation.
example : parseMacroInvocation "m![] } /*" =
    .error ⟨.lex, .unterminatedComment, ⟨7, 9⟩, none, "unterminated block comment"⟩ := by
  apply parseMacroInvocation_lex_error
  cbv

example : parseMacroInvocation "m!([)]" =
    .error ⟨.group, .mismatchedClose, ⟨4, 5⟩, some ⟨3, 4⟩, "mismatched closing delimiter"⟩ := by cbv

example : parseMacroInvocation "m! /*é*/" =
    .error ⟨.parse, .expected, ⟨9, 9⟩, none, "expected macro invocation delimiter group"⟩ := by cbv

private def semicolonSource := "m!{} /*é*/ ; next!()"

private theorem semicolonError : parseMacroInvocation semicolonSource =
    .error ⟨.parse, .trailingInput, ⟨12, 13⟩, none, "trailing input after macro invocation"⟩ := by cbv

example : ¬ ∃ raw stream ast, lex semicolonSource = .ok raw ∧ group raw = .ok stream ∧
    BareMacroInvocationPrefix stream.trees ast [] := by
  rintro ⟨raw, stream, ast, hlex, hgroup, written⟩
  have accepted := parseMacroInvocation_iff.mpr ⟨raw, stream, hlex, hgroup, written⟩
  rw [semicolonError] at accepted
  contradiction

example : parseMacroInvocation "m![] next!()" =
    .error ⟨.parse, .trailingInput, ⟨5, 9⟩, none, "trailing input after macro invocation"⟩ := by cbv

example : parseMacroInvocation "m![] /**é*/" =
    .error ⟨.parse, .trailingInput, ⟨5, 12⟩, none, "trailing input after macro invocation"⟩ := by cbv

/-- info: 'Silmaril.Languages.Rust.Frontend.parseMacroInvocation_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseMacroInvocation_iff

/-- info: 'Silmaril.Languages.Rust.Frontend.macroSourceStages_invariants' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macroSourceStages_invariants

/-- info: 'Silmaril.Languages.Rust.Frontend.parseMacroInvocation_lex_error' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseMacroInvocation_lex_error

/-- info: 'Silmaril.Languages.Rust.Frontend.parseMacroInvocation_group_error' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseMacroInvocation_group_error

/-- info: 'Silmaril.Languages.Rust.Frontend.parseMacroInvocation_prefix_error' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseMacroInvocation_prefix_error

/-- info: 'Silmaril.Languages.Rust.Frontend.parseMacroInvocation_trailing' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseMacroInvocation_trailing

end Silmaril.Languages.Rust.Frontend
