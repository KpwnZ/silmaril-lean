module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Range
import all Silmaril.Languages.Rust.Grammar.Range
import Silmaril.Languages.Rust.Grammar.Range.Thms
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

namespace Silmaril.Languages.Rust.Frontend

open Grammar

#print axioms parseRangeOperatorPrefix_iff
#print axioms parseRangeExprPrefix_iff

private def rangeFromSource (source : String) : Except Diagnostic (RangeExpr × List TokenTree) := do
  let stream ← (lex source).bind group
  parseRangeExprPrefix stream.eofByte stream.trees

example : parseRangeExpr "1..2" =
    .ok ⟨some (.natLit ⟨0, 1⟩ "1"), ⟨.exclusive, ⟨1, 2⟩, ⟨2, 3⟩, none, .alone⟩,
      some (.natLit ⟨3, 4⟩ "2")⟩ := by cbv

example : parseRangeExpr "/*λ*/..=12" =
    .ok ⟨none, ⟨.inclusive, ⟨6, 7⟩, ⟨8, 9⟩, some ⟨7, 8⟩, .alone⟩,
      some (.natLit ⟨9, 11⟩ "12")⟩ := by cbv

example : parseRangeExpr "1.." =
    .ok ⟨some (.natLit ⟨0, 1⟩ "1"), ⟨.exclusive, ⟨1, 2⟩, ⟨2, 3⟩, none, .alone⟩, none⟩ := by cbv

example : parseRangeExpr ".." =
    .ok ⟨none, ⟨.exclusive, ⟨0, 1⟩, ⟨1, 2⟩, none, .alone⟩, none⟩ := by cbv

example : rangeFromSource "0..=1, n" =
    .ok (⟨some (.natLit ⟨0, 1⟩ "0"), ⟨.inclusive, ⟨1, 2⟩, ⟨3, 4⟩, some ⟨2, 3⟩, .alone⟩,
      some (.natLit ⟨4, 5⟩ "1")⟩, [.leaf ⟨5, 6⟩ (.punct ',' .alone), .leaf ⟨7, 8⟩ (.word "n")]) := by cbv

example : rangeFromSource "..;z" =
    .ok (⟨none, ⟨.exclusive, ⟨0, 1⟩, ⟨1, 2⟩, none, .joint⟩, none⟩,
      [.leaf ⟨2, 3⟩ (.punct ';' .alone), .leaf ⟨3, 4⟩ (.word "z")]) := by cbv

private def issue (source : String) : Option (Phase × ErrorCode × Span) :=
  match parseRangeExpr source with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

example : issue "1...2" = some (.parse, .unsupported, ⟨1, 4⟩) := by cbv
example : issue "1...=2" = some (.parse, .unsupported, ⟨1, 4⟩) := by cbv

example :
    ¬ ∃ operator rest, RangeOperatorPrefix
      [.leaf ⟨0, 1⟩ (.punct '.' .joint), .leaf ⟨1, 2⟩ (.punct '.' .joint),
       .leaf ⟨2, 3⟩ (.punct '.' .alone)] operator rest := by
  rintro ⟨operator, rest, written⟩
  cases written with
  | exclusive boundary => exact boundary .dot

example : issue "1..=" = some (.parse, .expected, ⟨4, 4⟩) := by cbv
example : issue "..=;" = some (.parse, .expected, ⟨3, 4⟩) := by cbv
example : issue "1 . . 2" = some (.parse, .expected, ⟨2, 3⟩) := by cbv
example : issue "1.. =2" = some (.parse, .expected, ⟨4, 5⟩) := by cbv
example : issue "1..2..3" = some (.parse, .expected, ⟨4, 5⟩) := by cbv
example : issue "1..2+3" = some (.parse, .expected, ⟨4, 5⟩) := by cbv
example : issue "1..(2)" = some (.parse, .expected, ⟨3, 6⟩) := by cbv
example : issue "1..2;" = some (.parse, .trailingInput, ⟨4, 5⟩) := by cbv

end Silmaril.Languages.Rust.Frontend
