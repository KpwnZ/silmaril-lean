module

public import Silmaril.Languages.Rust.Frontend.Macro
public import Silmaril.Languages.Rust.Grammar.MacroInvocation.Thms
public import Silmaril.Languages.Rust.Token.Thms
public import Silmaril.Languages.Rust.Token.Group.Thms
import all Silmaril.Languages.Rust.Frontend.Macro

namespace Silmaril.Proofs.Languages.Rust.Frontend

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Frontend
open Silmaril.Languages.Rust.Grammar

private theorem parseMacroInvocation_of_grouped {source : String} {raw : RawStream}
    {stream : TokenStream} (hlex : lex source = .ok raw) (hgroup : group raw = .ok stream) :
    parseMacroInvocation source =
      match parseBareMacroInvocationPrefix stream.eofByte stream.trees with
      | .error diagnostic => .error diagnostic
      | .ok (invocation, []) => .ok invocation
      | .ok (_, extra :: _) => .error ⟨.parse, .trailingInput, extra.span, none,
          "trailing input after macro invocation"⟩ := by
  simp only [parseMacroInvocation, hlex, hgroup, bind, Except.bind, parseMacroInvocationPrefix]
  cases parseBareMacroInvocationPrefix stream.eofByte stream.trees with
  | error => rfl
  | ok result =>
    obtain ⟨invocation, rest⟩ := result
    cases rest <;> rfl

public theorem parseMacroInvocation_iff {source : String} {invocation : MacroInvocation} :
    parseMacroInvocation source = .ok invocation ↔
      ∃ raw stream, lex source = .ok raw ∧ group raw = .ok stream ∧
        BareMacroInvocationPrefix stream.trees invocation [] := by
  constructor
  · intro accepted
    cases hlex : lex source with
    | error diagnostic => simp [parseMacroInvocation, hlex, bind, Except.bind] at accepted
    | ok raw =>
      cases hgroup : group raw with
      | error diagnostic =>
        simp [parseMacroInvocation, hlex, hgroup, bind, Except.bind] at accepted
      | ok stream =>
        rw [parseMacroInvocation_of_grouped hlex hgroup] at accepted
        cases hprefix : parseBareMacroInvocationPrefix stream.eofByte stream.trees with
        | error diagnostic => simp [hprefix] at accepted
        | ok result =>
          obtain ⟨parsed, rest⟩ := result
          cases rest with
          | nil =>
            simp [hprefix] at accepted
            subst parsed
            exact ⟨raw, stream, rfl, hgroup, parseBareMacroInvocationPrefix_sound hprefix⟩
          | cons extra rest => simp [hprefix] at accepted
  · rintro ⟨raw, stream, hlex, hgroup, written⟩
    have hprefix := parseBareMacroInvocationPrefix_complete (eofByte := stream.eofByte) written
    simp [parseMacroInvocation_of_grouped hlex hgroup, hprefix]

public theorem macroSourceStages_invariants {source : String} {raw : RawStream}
    {stream : TokenStream} (hlex : lex source = .ok raw) (hgroup : group raw = .ok stream) :
    String.join (raw.lexemes.map Lexeme.text) = source ∧
      Lexeme.SpansCover 0 source.utf8ByteSize raw.lexemes ∧
      (∀ lexeme ∈ raw.lexemes,
        (⟨lexeme.span.startByte⟩ : String.Pos.Raw).IsValid source ∧
          (⟨lexeme.span.endByte⟩ : String.Pos.Raw).IsValid source) ∧
      stream.profile = raw.profile ∧ stream.eofByte = source.utf8ByteSize ∧
      scanPhysicalDelimiters (raw.lexemes.map Lexeme.kind) [] = some [] := by
  obtain ⟨reconstruct, rawEof⟩ := lex_lossless hlex
  obtain ⟨profile, groupedEof⟩ := group_preserves_profile_eofByte hgroup
  exact ⟨reconstruct, rawEof ▸ lex_spansCover hlex, fun _ member => lex_span_endpoints hlex member,
    profile, groupedEof.trans rawEof, (group_succeeds_iff_balanced raw).mp ⟨stream, hgroup⟩⟩

public theorem parseMacroInvocation_lex_error {source : String} {diagnostic : Diagnostic}
    (hlex : lex source = .error diagnostic) : parseMacroInvocation source = .error diagnostic := by
  simp [parseMacroInvocation, hlex, bind, Except.bind]

public theorem parseMacroInvocation_group_error {source : String} {raw : RawStream}
    {diagnostic : Diagnostic} (hlex : lex source = .ok raw) (hgroup : group raw = .error diagnostic) :
    parseMacroInvocation source = .error diagnostic := by
  simp [parseMacroInvocation, hlex, hgroup, bind, Except.bind]

public theorem parseMacroInvocation_prefix_error {source : String} {raw : RawStream}
    {stream : TokenStream} {diagnostic : Diagnostic}
    (hlex : lex source = .ok raw) (hgroup : group raw = .ok stream)
    (hprefix : parseMacroInvocationPrefix stream.eofByte stream.trees = .error diagnostic) :
    parseMacroInvocation source = .error diagnostic := by
  rw [parseMacroInvocationPrefix] at hprefix
  simp [parseMacroInvocation_of_grouped hlex hgroup, hprefix]

public theorem parseMacroInvocation_trailing {source : String} {raw : RawStream}
    {stream : TokenStream} {invocation : MacroInvocation} {extra : TokenTree} {rest : List TokenTree}
    (hlex : lex source = .ok raw) (hgroup : group raw = .ok stream)
    (written : BareMacroInvocationPrefix stream.trees invocation (extra :: rest)) :
    parseMacroInvocation source = .error
      ⟨.parse, .trailingInput, extra.span, none, "trailing input after macro invocation"⟩ := by
  have hprefix := parseBareMacroInvocationPrefix_complete (eofByte := stream.eofByte) written
  simp [parseMacroInvocation_of_grouped hlex hgroup, hprefix]

end Silmaril.Proofs.Languages.Rust.Frontend
