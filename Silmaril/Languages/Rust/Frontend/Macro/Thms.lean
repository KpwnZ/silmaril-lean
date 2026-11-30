module

public import Silmaril.Languages.Rust.Frontend.Macro
public import Silmaril.Languages.Rust.Grammar.MacroInvocation.Defs
public import Silmaril.Languages.Rust.Token.Lex
public import Silmaril.Languages.Rust.Token.Group
public import Silmaril.Languages.Rust.Token.Group.Defs
import Silmaril.Proofs.Languages.Rust.Frontend.Macro

/-! # Source correspondence for one bare Rust macro invocation

The source contract witnesses the production `lex` and `group` calls. Syntax
recognition after those stages is specified by the independent grouped grammar.
The opaque payload retains the grouping projection, including generated doc
attributes. The contract stops at the invocation AST, before macro definitions,
expansion, or item parsing.
-/

public section

namespace Silmaril.Languages.Rust.Frontend

open Grammar

/-- The facade accepts exactly a bare invocation derivation over the grouped
source with an empty sibling suffix. It returns the exact path, bang, payload,
and invocation spans. Ordinary trailing trivia may be dropped by grouping.
A semicolon, another invocation, or a projected doc attribute leaves siblings. -/
theorem parseMacroInvocation_iff {source : String} {invocation : MacroInvocation} :
    parseMacroInvocation source = .ok invocation ↔
      ∃ raw stream, lex source = .ok raw ∧ group raw = .ok stream ∧
        BareMacroInvocationPrefix stream.trees invocation [] :=
  Proofs.Languages.Rust.Frontend.parseMacroInvocation_iff

/-- The stage witnesses in `parseMacroInvocation_iff` account for all source
bytes, including trivia. UTF-8 coverage and endpoint validity are stated on
the raw lexemes. The grouped stream inherits the profile and source EOF, and
grouping success certifies balanced physical delimiters before projection. -/
theorem macroSourceStages_invariants {source : String} {raw : RawStream}
    {stream : TokenStream} (hlex : lex source = .ok raw) (hgroup : group raw = .ok stream) :
    String.join (raw.lexemes.map Lexeme.text) = source ∧
      Lexeme.SpansCover 0 source.utf8ByteSize raw.lexemes ∧
      (∀ lexeme ∈ raw.lexemes,
        (⟨lexeme.span.startByte⟩ : String.Pos.Raw).IsValid source ∧
          (⟨lexeme.span.endByte⟩ : String.Pos.Raw).IsValid source) ∧
      stream.profile = raw.profile ∧ stream.eofByte = source.utf8ByteSize ∧
      scanPhysicalDelimiters (raw.lexemes.map Lexeme.kind) [] = some [] :=
  Proofs.Languages.Rust.Frontend.macroSourceStages_invariants hlex hgroup

/-- A lexical error anywhere in the source is returned with its entire diagnostic. -/
theorem parseMacroInvocation_lex_error {source : String} {diagnostic : Diagnostic}
    (hlex : lex source = .error diagnostic) : parseMacroInvocation source = .error diagnostic :=
  Proofs.Languages.Rust.Frontend.parseMacroInvocation_lex_error hlex

/-- After lexing, a grouping error is returned with its entire diagnostic. -/
theorem parseMacroInvocation_group_error {source : String} {raw : RawStream}
    {diagnostic : Diagnostic} (hlex : lex source = .ok raw) (hgroup : group raw = .error diagnostic) :
    parseMacroInvocation source = .error diagnostic :=
  Proofs.Languages.Rust.Frontend.parseMacroInvocation_group_error hlex hgroup

/-- After grouping, the facade passes the stream's EOF offset to the prefix
parser and returns any prefix error with its entire diagnostic. -/
theorem parseMacroInvocation_prefix_error {source : String} {raw : RawStream}
    {stream : TokenStream} {diagnostic : Diagnostic}
    (hlex : lex source = .ok raw) (hgroup : group raw = .ok stream)
    (hprefix : parseMacroInvocationPrefix stream.eofByte stream.trees = .error diagnostic) :
    parseMacroInvocation source = .error diagnostic :=
  Proofs.Languages.Rust.Frontend.parseMacroInvocation_prefix_error hlex hgroup hprefix

/-- A derivation with a nonempty suffix yields a trailing-input diagnostic at
its first sibling. The suffix includes a semicolon when one was written. -/
theorem parseMacroInvocation_trailing {source : String} {raw : RawStream}
    {stream : TokenStream} {invocation : MacroInvocation} {extra : TokenTree} {rest : List TokenTree}
    (hlex : lex source = .ok raw) (hgroup : group raw = .ok stream)
    (written : BareMacroInvocationPrefix stream.trees invocation (extra :: rest)) :
    parseMacroInvocation source = .error
      ⟨.parse, .trailingInput, extra.span, none, "trailing input after macro invocation"⟩ :=
  Proofs.Languages.Rust.Frontend.parseMacroInvocation_trailing hlex hgroup written

end Silmaril.Languages.Rust.Frontend
