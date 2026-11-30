module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
meta import Silmaril.Languages.Rust.Source.Defs
meta import Silmaril.Languages.Rust.Token.Defs
meta import Silmaril.Languages.Rust.Token.Group
meta import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust

private def bom : String := String.singleton (Char.ofNat 0xfeff)

private def rawView (source : String) : Option (Nat × List Lexeme) :=
  (lex source).toOption.map fun raw => (raw.eofByte, raw.lexemes)

private def grouped (source : String) : Except Diagnostic TokenStream :=
  (lex source).bind group

private def groupView (source : String) : Option (Nat × List TokenTree) :=
  (grouped source).toOption.map fun stream => (stream.eofByte, stream.trees)

private def issue (source : String) : Option (Phase × ErrorCode × Span × Option Span) :=
  match grouped source with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span, d.relatedSpan)

private def interpreter := "#!/usr/bin/env é🦀 (}]"

example : rawView (bom ++ interpreter ++ "\r\n{x}") =
    some (33, [⟨⟨0, 3⟩, .bom, bom⟩, ⟨⟨3, 28⟩, .shebang, interpreter⟩,
      ⟨⟨28, 30⟩, .whitespace, "\r\n"⟩, ⟨⟨30, 31⟩, .openDelim .brace, "{"⟩,
      ⟨⟨31, 32⟩, .word false, "x"⟩, ⟨⟨32, 33⟩, .closeDelim .brace, "}"⟩]) := by cbv

example : groupView (bom ++ interpreter ++ "\r\n{x}") =
    some (33, [.group .brace ⟨30, 31⟩ ⟨32, 33⟩ [.leaf ⟨31, 32⟩ (.word "x")]]) := by cbv

#guard rawView (bom ++ "#!é🦀\r\n{é𐐀}") =
    some (21, [⟨⟨0, 3⟩, .bom, bom⟩, ⟨⟨3, 11⟩, .shebang, "#!é🦀"⟩,
      ⟨⟨11, 13⟩, .whitespace, "\r\n"⟩, ⟨⟨13, 14⟩, .openDelim .brace, "{"⟩,
      ⟨⟨14, 20⟩, .word false, "é𐐀"⟩, ⟨⟨20, 21⟩, .closeDelim .brace, "}"⟩])

example : rawView "" = some (0, []) := by cbv

example : rawView bom = some (3, [⟨⟨0, 3⟩, .bom, bom⟩]) := by cbv
example : groupView bom = some (3, []) := by cbv
example : rawView "#!" = some (2, [⟨⟨0, 2⟩, .shebang, "#!"⟩]) := by cbv
example : groupView "#!/" = some (3, []) := by cbv

-- LF and CRLF stay in whitespace. An isolated CR in the body or at EOF stays in the shebang.
example : rawView "#!\n" = some (3,
    [⟨⟨0, 2⟩, .shebang, "#!"⟩, ⟨⟨2, 3⟩, .whitespace, "\n"⟩]) := by cbv
example : rawView "#!x\r[\r" = some (6, [⟨⟨0, 6⟩, .shebang, "#!x\r[\r"⟩]) := by cbv
example : rawView "#!x\r[\r\r\n" = some (8,
    [⟨⟨0, 5⟩, .shebang, "#!x\r["⟩, ⟨⟨5, 8⟩, .whitespace, "\r\r\n"⟩]) := by cbv

-- Only the initial position (after the optional BOM) can start a shebang.
example : rawView " #!]" = some (4, [⟨⟨0, 1⟩, .whitespace, " "⟩,
    ⟨⟨1, 2⟩, .punct '#', "#"⟩, ⟨⟨2, 3⟩, .punct '!', "!"⟩,
    ⟨⟨3, 4⟩, .closeDelim .bracket, "]"⟩]) := by cbv
example : issue " #!]" = some (.group, .unexpectedClose, ⟨3, 4⟩, none) := by cbv
example : issue (bom ++ " #!]") = some (.group, .unexpectedClose, ⟨6, 7⟩, none) := by cbv
example : issue "#!x\n#!]" = some (.group, .unexpectedClose, ⟨6, 7⟩, none) := by cbv
example : issue "# !]" = some (.group, .unexpectedClose, ⟨3, 4⟩, none) := by cbv
#guard issue (bom ++ bom ++ "#!x") = some (.lex, .unsupported, ⟨3, 6⟩, none)
#guard issue (" " ++ bom) = some (.lex, .unsupported, ⟨1, 4⟩, none)
#guard issue ("#!x\né" ++ bom) = some (.lex, .unsupported, ⟨6, 9⟩, none)

example : groupView "#![x]" = some (5, [.leaf ⟨0, 1⟩ (.punct '#' .joint),
    .leaf ⟨1, 2⟩ (.punct '!' .alone),
    .group .bracket ⟨2, 3⟩ ⟨4, 5⟩ [.leaf ⟨3, 4⟩ (.word "x")]]) := by cbv

private def spacedAttr := bom ++ "#! \t/*é/* */*/ // [ignored]\r\n[x]"

example : rawView spacedAttr = some (36, [⟨⟨0, 3⟩, .bom, bom⟩,
    ⟨⟨3, 4⟩, .punct '#', "#"⟩, ⟨⟨4, 5⟩, .punct '!', "!"⟩, ⟨⟨5, 7⟩, .whitespace, " \t"⟩,
    ⟨⟨7, 18⟩, .blockComment, "/*é/* */*/"⟩, ⟨⟨18, 19⟩, .whitespace, " "⟩,
    ⟨⟨19, 31⟩, .lineComment, "// [ignored]"⟩, ⟨⟨31, 33⟩, .whitespace, "\r\n"⟩,
    ⟨⟨33, 34⟩, .openDelim .bracket, "["⟩, ⟨⟨34, 35⟩, .word false, "x"⟩,
    ⟨⟨35, 36⟩, .closeDelim .bracket, "]"⟩]) := by cbv

example : rawView "#!\r[]" = some (5, [⟨⟨0, 1⟩, .punct '#', "#"⟩,
    ⟨⟨1, 2⟩, .punct '!', "!"⟩, ⟨⟨2, 3⟩, .whitespace, "\r"⟩,
    ⟨⟨3, 4⟩, .openDelim .bracket, "["⟩, ⟨⟨4, 5⟩, .closeDelim .bracket, "]"⟩]) := by cbv

-- All four doc forms stop lookahead, even with a bracket after the comment.
#guard ["#!/**d*/ [x]", "#!/*!d*/ [x]", "#!///d", "#!//!d"].all fun source =>
  let stop := source.utf8ByteSize
  rawView source == some (stop, [⟨⟨0, stop⟩, .shebang, source⟩])

example : groupView "#!\n//!d\n[x]" = some (11, [
    .leaf ⟨3, 7⟩ (.punct '#' .alone), .leaf ⟨3, 7⟩ (.punct '!' .alone),
    .group .bracket ⟨3, 7⟩ ⟨3, 7⟩ [.leaf ⟨3, 7⟩ (.word "doc"),
      .leaf ⟨3, 7⟩ (.punct '=' .alone), .leaf ⟨3, 7⟩ (.literal .string "\"d\"")],
    .group .bracket ⟨8, 9⟩ ⟨10, 11⟩ [.leaf ⟨9, 10⟩ (.word "x")]]) := by cbv

-- Physical delimiters in the body still control grouping and its diagnostics.
example : issue (bom ++ "#! (]\n{)") =
    some (.group, .mismatchedClose, ⟨10, 11⟩, some ⟨9, 10⟩) := by cbv
example : issue (bom ++ "#! (]\n{") =
    some (.group, .unclosedGroup, ⟨10, 10⟩, some ⟨9, 10⟩) := by cbv

end Silmaril.Languages.Rust
