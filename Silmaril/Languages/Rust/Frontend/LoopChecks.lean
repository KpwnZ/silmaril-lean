module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

/-! # Rust 2024 loop and jump syntax fixtures -/

namespace Silmaril.Languages.Rust.Frontend

set_option maxRecDepth 4096

@[local cbv_eval] private theorem lifetimeSpelling (text : String) :
    (text.drop 1).toString = String.ofList (text.toList.drop 1) := by
  apply String.toList_inj.mp
  simp [String.Slice.toString_eq, String.toList_copy_drop]

private def identAt (start stop : Nat) (text : String) : Ident := ⟨⟨start, stop⟩, text, false⟩

private def pathAt (start stop : Nat) (text : String) : Expr :=
  .path ⟨start, stop⟩ (identAt start stop text) []

-- The nested loop is a statement and the unresolved break is a tail. UTF-8
-- spans cover both parts of the label, including its original raw marker.
example : parseExpr "/*π*/ 'r#東京9 /*x*/: loop { 'β: loop { continue 'r#東京9; }; break 'é } //tail" =
    .ok (.loopExpr ⟨7, 80⟩ (some ⟨⟨⟨7, 8⟩, ⟨8, 17⟩, "r#東京9"⟩, ⟨23, 24⟩⟩)
      ⟨25, 29⟩ ⟨30, 31⟩ ⟨79, 80⟩
      (.mk ⟨30, 80⟩ [.exprSemi ⟨32, 67⟩ (.loopExpr ⟨32, 66⟩
        (some ⟨⟨⟨32, 33⟩, ⟨33, 35⟩, "β"⟩, ⟨35, 36⟩⟩) ⟨37, 41⟩ ⟨42, 43⟩ ⟨65, 66⟩
        (.mk ⟨42, 66⟩ [.exprSemi ⟨44, 64⟩
          (.continueExpr ⟨44, 63⟩ ⟨44, 52⟩ ⟨⟨53, 54⟩, ⟨54, 63⟩, "r#東京9"⟩)] none))]
        (some (.breakExpr ⟨68, 78⟩ ⟨68, 73⟩ ⟨⟨74, 75⟩, ⟨75, 78⟩, "é"⟩ none)))) := by cbv

example : parseExpr "'a: loop { break 'a 0x01; }" =
    .ok (.loopExpr ⟨0, 27⟩ (some ⟨⟨⟨0, 1⟩, ⟨1, 2⟩, "a"⟩, ⟨2, 3⟩⟩)
      ⟨4, 8⟩ ⟨9, 10⟩ ⟨26, 27⟩
      (.mk ⟨9, 27⟩ [.exprSemi ⟨11, 25⟩
        (.breakExpr ⟨11, 24⟩ ⟨11, 16⟩ ⟨⟨17, 18⟩, ⟨18, 19⟩, "a"⟩
          (some (.numericLit ⟨20, 24⟩ .hexadecimal "0x01")))] none)) := by cbv

-- Break values use expression precedence, and the argument comma remains
-- available to the call parser.
example : parseExpr "f(break 'a x = &raw const *y.m(), continue 'b, next)" =
    .ok (.call ⟨0, 52⟩ (pathAt 0 1 "f")
      [.breakExpr ⟨2, 32⟩ ⟨2, 7⟩ ⟨⟨8, 9⟩, ⟨9, 10⟩, "a"⟩
        (some (.assign ⟨11, 32⟩ (pathAt 11 12 "x")
          (.rawBorrow ⟨15, 32⟩ ⟨15, 16⟩ ⟨16, 19⟩ ⟨20, 25⟩ .immutable
            (.deref ⟨26, 32⟩ (.methodCall ⟨27, 32⟩ (pathAt 27 28 "y") ⟨28, 29⟩
              (identAt 29 30 "m") none ⟨30, 32⟩ []))))),
       .continueExpr ⟨34, 45⟩ ⟨34, 42⟩ ⟨⟨43, 44⟩, ⟨44, 45⟩, "b"⟩,
       pathAt 47 51 "next"]) := by cbv

private def fnPrefix (source : String) : Except Diagnostic (FnItem × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseFnPrefix stream.eofByte stream.trees

-- The reference lifetime grammar and the sibling function tokens survive the
-- same parse, while the raw keyword spelling is legal as a label.
example : fnPrefix "fn f(x: &'_ (), y: &'static ()) { 'r#static: loop { break 'r#static; } } fn g(){}" =
    .ok (⟨⟨0, 72⟩, identAt 3 4 "f", [],
      [⟨⟨5, 14⟩, ⟨⟨5, 6⟩, identAt 5 6 "x", .immutable⟩,
        .ref ⟨8, 14⟩ (some ⟨⟨9, 11⟩, "_"⟩) .immutable (.unit ⟨12, 14⟩)⟩,
       ⟨⟨16, 30⟩, ⟨⟨16, 17⟩, identAt 16 17 "y", .immutable⟩,
        .ref ⟨19, 30⟩ (some ⟨⟨20, 27⟩, "static"⟩) .immutable (.unit ⟨28, 30⟩)⟩],
      none, .mk ⟨32, 72⟩ [] (some (.loopExpr ⟨34, 70⟩
        (some ⟨⟨⟨34, 35⟩, ⟨35, 43⟩, "r#static"⟩, ⟨43, 44⟩⟩) ⟨45, 49⟩ ⟨50, 51⟩ ⟨69, 70⟩
        (.mk ⟨50, 70⟩ [.exprSemi ⟨52, 68⟩
          (.breakExpr ⟨52, 67⟩ ⟨52, 57⟩ ⟨⟨58, 59⟩, ⟨59, 67⟩, "r#static"⟩ none)] none)))⟩,
      [.leaf ⟨73, 75⟩ (.word "fn"), .leaf ⟨76, 77⟩ (.word "g"),
       .group .paren ⟨77, 78⟩ ⟨78, 79⟩ [], .group .brace ⟨79, 80⟩ ⟨80, 81⟩ []]) := by cbv

example : parseExpr "{loop {}; loop {}}" =
    .ok (.block (.mk ⟨0, 18⟩
      [.exprSemi ⟨1, 9⟩ (.loopExpr ⟨1, 8⟩ none ⟨1, 5⟩ ⟨6, 7⟩ ⟨7, 8⟩ (.mk ⟨6, 8⟩ [] none))]
      (some (.loopExpr ⟨10, 17⟩ none ⟨10, 14⟩ ⟨15, 16⟩ ⟨16, 17⟩ (.mk ⟨15, 17⟩ [] none))))) := by cbv

example : parseExpr "{loop {}.m()}" =
    .ok (.block (.mk ⟨0, 13⟩ [] (some (.methodCall ⟨1, 12⟩
      (.loopExpr ⟨1, 8⟩ none ⟨1, 5⟩ ⟨6, 7⟩ ⟨7, 8⟩ (.mk ⟨6, 8⟩ [] none))
      ⟨8, 9⟩ (identAt 9 10 "m") none ⟨10, 12⟩ [])))) := by cbv

example : parseExpr "{break 'a ()}" =
    .ok (.block (.mk ⟨0, 13⟩ [] (some (.breakExpr ⟨1, 12⟩ ⟨1, 6⟩
      ⟨⟨7, 8⟩, ⟨8, 9⟩, "a"⟩ (some (.unit ⟨10, 12⟩)))))) := by cbv

example : parseExpr "r#loop(r#break, r#continue)" =
    .ok (.call ⟨0, 27⟩ (.path ⟨0, 6⟩ ⟨⟨0, 6⟩, "loop", true⟩ [])
      [.path ⟨7, 14⟩ ⟨⟨7, 14⟩, "break", true⟩ [],
       .path ⟨16, 26⟩ ⟨⟨16, 26⟩, "continue", true⟩ []]) := by cbv

private def issue {α : Type} (result : Except Diagnostic α) : Option (Phase × ErrorCode × Span) :=
  match result with
  | .error d => some (d.phase, d.code, d.span)
  | .ok _ => none

-- Spacing is part of the grouped lifetime contract.
example : issue (Grammar.parseExprTrees 4 [
      .leaf ⟨0, 1⟩ (.punct '\'' .alone), .leaf ⟨2, 3⟩ (.word "a"),
      .leaf ⟨3, 4⟩ (.punct ':' .alone)]) = some (.parse, .expected, ⟨0, 1⟩) := by cbv

example : ([
    ("'a loop {}", ⟨3, 7⟩),
    ("'a:: loop {}", ⟨2, 3⟩),
    ("'a: : loop {}", ⟨4, 5⟩),
    ("'a: r#loop {}", ⟨4, 10⟩),
    ("'a: loop ()", ⟨9, 11⟩),
    ("'λ\"q\": loop {}", ⟨3, 6⟩),
    ("'a: {}", ⟨4, 6⟩),
    ("'a: while x {}", ⟨4, 9⟩),
    ("'a: for x in y {}", ⟨4, 7⟩),
    ("'_: loop {}", ⟨0, 2⟩),
    ("'static: loop {}", ⟨0, 7⟩),
    ("'gen: loop {}", ⟨0, 4⟩),
    ("break 'static", ⟨6, 13⟩),
    ("continue '_", ⟨9, 11⟩),
    ("{continue 'a 1}", ⟨13, 14⟩),
    ("break 1", ⟨6, 7⟩),
    ("continue", ⟨8, 8⟩),
    ("break 'a: loop {}", ⟨8, 9⟩),
    ("break 'a 1..2", ⟨10, 11⟩),
    ("break 'a a b", ⟨11, 12⟩),
    ("break 'a x == y", ⟨11, 12⟩),
    ("break 'a x => y", ⟨11, 12⟩),
    ("{ 'a: loop {} (); }", ⟨14, 16⟩),
    ("{ break 'a; continue }", ⟨21, 21⟩)] : List (String × Span)).all
      (fun (source, span) => issue (parseExpr source) == some (.parse, .expected, span)) = true := by cbv

example : ([
    ("'λ': loop {}", .parse, ⟨0, 4⟩),
    ("break 'a'", .parse, ⟨6, 9⟩),
    ("break 'a 'λ'", .parse, ⟨9, 13⟩),
    ("'aλ': loop {}", .lex, ⟨0, 5⟩),
    ("break '0x1", .lex, ⟨6, 10⟩),
    ("continue 'r#_", .lex, ⟨9, 13⟩),
    ("'r#crate: loop {}", .lex, ⟨0, 8⟩)] : List (String × Phase × Span)).all
    (fun (source, phase, span) =>
      let code := if phase == .lex then ErrorCode.invalidLexeme else .expected
      issue (parseExpr source) == some (phase, code, span)) = true := by cbv

example : issue (parseExpr "'a: loop {}; next") = some (.parse, .trailingInput, ⟨11, 12⟩) := by cbv

end Silmaril.Languages.Rust.Frontend
