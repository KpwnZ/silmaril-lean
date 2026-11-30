module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Macro
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import Silmaril.Languages.Rust.Grammar.MacroInvocation.Thms
import all Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Grammar.SimplePath.Thms
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

/-! # Bare macro correspondence checks through the source frontend -/

namespace Silmaril.Languages.Rust.Frontend

open Grammar

private def grouped (source : String) : Except Diagnostic TokenStream :=
  (lex source).bind group

private def parseGroupedPrefix (source : String) :
    Except Diagnostic (MacroInvocation × List TokenTree) := do
  let stream ← grouped source
  parseMacroInvocationPrefix stream.eofByte stream.trees

private def rootedSource := "::dep::r#gen!({x}) ; after![]"

private def rootedInvocation : MacroInvocation :=
  ⟨⟨0, 18⟩, ⟨⟨0, 12⟩, some ⟨0, 2⟩, ⟨⟨2, 5⟩, "dep"⟩, [⟨⟨5, 7⟩, ⟨⟨7, 12⟩, "r#gen"⟩⟩]⟩,
    ⟨12, 13⟩, ⟨.paren, ⟨13, 14⟩, ⟨17, 18⟩,
      [.group .brace ⟨14, 15⟩ ⟨16, 17⟩ [.leaf ⟨15, 16⟩ (.word "x")]]⟩⟩

private def rootedRemainder : List TokenTree :=
  [.leaf ⟨19, 20⟩ (.punct ';' .alone), .leaf ⟨21, 26⟩ (.word "after"),
   .leaf ⟨26, 27⟩ (.punct '!' .alone), .group .bracket ⟨27, 28⟩ ⟨28, 29⟩ []]

private theorem rootedParse :
    parseGroupedPrefix rootedSource = .ok (rootedInvocation, rootedRemainder) := by cbv

-- Soundness applies to the actual grouped source and its exact frontend result.
example : match grouped rootedSource with
    | .error _ => False
    | .ok stream => BareMacroInvocationPrefix stream.trees rootedInvocation rootedRemainder := by
  have parsed := rootedParse
  unfold parseGroupedPrefix at parsed
  cases h : grouped rootedSource with
  | error => simp [h, bind, Except.bind] at parsed
  | ok stream =>
    apply parseBareMacroInvocationPrefix_sound (eofByte := stream.eofByte)
    simpa [h, bind, Except.bind, parseMacroInvocationPrefix] using parsed

-- A malformed path in the remainder is left for the caller.
example : parseGroupedPrefix "self![] next::" = .ok
    (⟨⟨0, 7⟩, ⟨⟨0, 4⟩, none, ⟨⟨0, 4⟩, "self"⟩, []⟩,
      ⟨4, 5⟩, ⟨.bracket, ⟨5, 6⟩, ⟨6, 7⟩, []⟩⟩,
     [.leaf ⟨8, 12⟩ (.word "next"), .leaf ⟨12, 13⟩ (.punct ':' .joint),
      .leaf ⟨13, 14⟩ (.punct ':' .alone)]) := by cbv

example : parseMacroInvocation "r#gen!{}" = .ok
    ⟨⟨0, 8⟩, ⟨⟨0, 5⟩, none, ⟨⟨0, 5⟩, "r#gen"⟩, []⟩,
      ⟨5, 6⟩, ⟨.brace, ⟨6, 7⟩, ⟨7, 8⟩, []⟩⟩ := by cbv

private def issue (source : String) : Option (Phase × ErrorCode × Span) :=
  match parseGroupedPrefix source with
  | .ok _ => none
  | .error diagnostic => some (diagnostic.phase, diagnostic.code, diagnostic.span)

example : issue "m::![]" = some (.parse, .expected, ⟨3, 4⟩) := by cbv
example : issue "m!=[]" = some (.parse, .expected, ⟨1, 3⟩) := by cbv

/-- info: 'Silmaril.Languages.Rust.Grammar.parseSimplePathPrefix_sound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseSimplePathPrefix_sound

/-- info: 'Silmaril.Languages.Rust.Grammar.parseSimplePathPrefix_complete' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseSimplePathPrefix_complete

/-- info: 'Silmaril.Languages.Rust.Grammar.parseBareMacroInvocationPrefix_sound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseBareMacroInvocationPrefix_sound

/-- info: 'Silmaril.Languages.Rust.Grammar.parseBareMacroInvocationPrefix_complete' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseBareMacroInvocationPrefix_complete

end Silmaril.Languages.Rust.Frontend
