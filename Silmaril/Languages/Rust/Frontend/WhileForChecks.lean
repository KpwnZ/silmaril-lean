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

/-! # Rust 2024 while, for and unlabeled jump fixtures -/

namespace Silmaril.Languages.Rust.Frontend

set_option maxRecDepth 4096

@[local cbv_eval] private theorem lifetimeSpelling (text : String) :
    (text.drop 1).toString = String.ofList (text.toList.drop 1) := by
  apply String.toList_inj.mp
  simp [String.Slice.toString_eq, String.toList_copy_drop]

private def identAt (start stop : Nat) (text : String) (raw := false) : Ident :=
  ⟨⟨start, stop⟩, text, raw⟩

private def pathAt (start stop : Nat) (text : String) (raw := false) : Expr :=
  .path ⟨start, stop⟩ (identAt start stop text raw) []

-- The inner loop has a semicolon, the outer block has a tail, and the
-- parser preserves the value even where Rust later diagnoses it.
example : parseExpr
    "/*π*/ 'r#gen: while *p.m() { 'λ: for r#東京 in r#in() { continue; }; break 0x2 }" =
    .ok (.whileExpr ⟨7, 84⟩ (some ⟨⟨⟨7, 8⟩, ⟨8, 13⟩, "r#gen"⟩, ⟨13, 14⟩⟩) ⟨15, 20⟩
      (.deref ⟨21, 27⟩ (.methodCall ⟨22, 27⟩ (pathAt 22 23 "p") ⟨23, 24⟩
        (identAt 24 25 "m") none ⟨25, 27⟩ []))
      ⟨28, 29⟩ ⟨83, 84⟩
      (.mk ⟨28, 84⟩ [.exprSemi ⟨30, 72⟩
        (.forExpr ⟨30, 71⟩ (some ⟨⟨⟨30, 31⟩, ⟨31, 33⟩, "λ"⟩, ⟨33, 34⟩⟩) ⟨35, 38⟩
          (identAt 39 47 "東京" true) ⟨48, 50⟩
          (.call ⟨51, 57⟩ (pathAt 51 55 "in" true) []) ⟨58, 59⟩ ⟨70, 71⟩
          (.mk ⟨58, 71⟩ [.exprSemi ⟨60, 69⟩ (.unlabeledContinue ⟨60, 68⟩)] none))]
        (some (.unlabeledBreak ⟨73, 82⟩ ⟨73, 78⟩
          (some (.numericLit ⟨79, 82⟩ .hexadecimal "0x2")))))) := by cbv

private def fnPrefix (source : String) : Except Diagnostic (FnItem × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseFnPrefix stream.eofByte stream.trees

-- A block iterator and loop body have separate braces. Neither changes the
-- following siblings in the function prefix API.
example : fnPrefix "fn f(){for i in {xs} {break}; while p {continue}} fn g(){}" =
    .ok (⟨⟨0, 49⟩, identAt 3 4 "f", [], [], none,
      .mk ⟨6, 49⟩ [.exprSemi ⟨7, 29⟩
        (.forExpr ⟨7, 28⟩ none ⟨7, 10⟩ (identAt 11 12 "i") ⟨13, 15⟩
          (.block (.mk ⟨16, 20⟩ [] (some (pathAt 17 19 "xs")))) ⟨21, 22⟩ ⟨27, 28⟩
          (.mk ⟨21, 28⟩ [] (some (.unlabeledBreak ⟨22, 27⟩ ⟨22, 27⟩ none))))]
        (some (.whileExpr ⟨30, 48⟩ none ⟨30, 35⟩ (pathAt 36 37 "p") ⟨38, 39⟩ ⟨47, 48⟩
          (.mk ⟨38, 48⟩ [] (some (.unlabeledContinue ⟨39, 47⟩)))))⟩,
      [.leaf ⟨50, 52⟩ (.word "fn"), .leaf ⟨53, 54⟩ (.word "g"),
       .group .paren ⟨54, 55⟩ ⟨55, 56⟩ [], .group .brace ⟨56, 57⟩ ⟨57, 58⟩ []]) := by cbv

-- Break values contain the complete assignment spine. The comma stays with the call.
example : parseExpr "f(break x = y = *z.m(), break, continue)" =
    .ok (.call ⟨0, 40⟩ (pathAt 0 1 "f")
      [.unlabeledBreak ⟨2, 22⟩ ⟨2, 7⟩ (some (.assign ⟨8, 22⟩ (pathAt 8 9 "x")
        (.assign ⟨12, 22⟩ (pathAt 12 13 "y") (.deref ⟨16, 22⟩
          (.methodCall ⟨17, 22⟩ (pathAt 17 18 "z") ⟨18, 19⟩ (identAt 19 20 "m") none ⟨20, 22⟩ []))))),
       .unlabeledBreak ⟨24, 29⟩ ⟨24, 29⟩ none, .unlabeledContinue ⟨31, 39⟩]) := by cbv

-- A loop-header brace is available to the body, even after a labeled break
-- or a break value. Parentheses let a break value itself begin with a brace.
example : parseExpr "for x in break 'l {}" =
    .ok (.forExpr ⟨0, 20⟩ none ⟨0, 3⟩ (identAt 4 5 "x") ⟨6, 8⟩
      (.breakExpr ⟨9, 17⟩ ⟨9, 14⟩ ⟨⟨15, 16⟩, ⟨16, 17⟩, "l"⟩ none)
      ⟨18, 19⟩ ⟨19, 20⟩ (.mk ⟨18, 20⟩ [] none)) := by cbv

example : parseExpr "while break x = y {}" =
    .ok (.whileExpr ⟨0, 20⟩ none ⟨0, 5⟩
      (.unlabeledBreak ⟨6, 17⟩ ⟨6, 11⟩
        (some (.assign ⟨12, 17⟩ (pathAt 12 13 "x") (pathAt 16 17 "y"))))
      ⟨18, 19⟩ ⟨19, 20⟩ (.mk ⟨18, 20⟩ [] none)) := by cbv

example : parseExpr "while (break {1}) { break }" =
    .ok (.whileExpr ⟨0, 27⟩ none ⟨0, 5⟩
      (.paren ⟨6, 17⟩ (.unlabeledBreak ⟨7, 16⟩ ⟨7, 12⟩
        (some (.block (.mk ⟨13, 16⟩ [] (some (.natLit ⟨14, 15⟩ "1")))))))
      ⟨18, 19⟩ ⟨26, 27⟩ (.mk ⟨18, 27⟩ [] (some (.unlabeledBreak ⟨20, 25⟩ ⟨20, 25⟩ none)))) := by cbv

example : parseExpr "{while p {}.m()}" =
    .ok (.block (.mk ⟨0, 16⟩ [] (some (.methodCall ⟨1, 15⟩
      (.whileExpr ⟨1, 11⟩ none ⟨1, 6⟩ (pathAt 7 8 "p") ⟨9, 10⟩ ⟨10, 11⟩ (.mk ⟨9, 11⟩ [] none))
      ⟨11, 12⟩ (identAt 12 13 "m") none ⟨13, 15⟩ [])))) := by cbv

example : parseExpr "r#while(r#for,r#in,r#break,r#continue)" =
    .ok (.call ⟨0, 38⟩ (pathAt 0 7 "while" true)
      [pathAt 8 13 "for" true, pathAt 14 18 "in" true,
       pathAt 19 26 "break" true, pathAt 27 37 "continue" true]) := by cbv

private def issue (source : String) : Option (Phase × ErrorCode × Span) :=
  match parseExpr source with
  | .error d => some (d.phase, d.code, d.span)
  | .ok _ => none

example : ([
    ("for _ in x {}", ⟨4, 5⟩),
    ("for mut x in xs {}", ⟨4, 7⟩),
    ("for ref x in xs {}", ⟨4, 7⟩),
    ("for (x,y) in xs {}", ⟨4, 9⟩),
    ("for Some(x) in xs {}", ⟨8, 11⟩),
    ("for x @ y in xs {}", ⟨6, 7⟩),
    ("for in in xs {}", ⟨4, 6⟩),
    ("for x r#in xs {}", ⟨6, 10⟩),
    ("for x of xs {}", ⟨6, 8⟩),
    ("for x in {}", ⟨11, 11⟩),
    ("for x in xs()", ⟨13, 13⟩),
    ("for x in 0..1 {}", ⟨10, 11⟩),
    ("while let x = y {}", ⟨6, 9⟩),
    ("while {}", ⟨8, 8⟩),
    ("while p == q {}", ⟨8, 9⟩),
    ("while p []", ⟨8, 10⟩),
    ("{while p {} ();}", ⟨12, 14⟩),
    ("{for x in xs {} ()}", ⟨16, 18⟩),
    ("{continue 1}", ⟨10, 11⟩),
    ("break x => y", ⟨8, 9⟩),
    ("break 'l: while p {}", ⟨8, 9⟩),
    ("'a:: for x in xs {}", ⟨2, 3⟩),
    ("'_: while p {}", ⟨0, 2⟩),
    ("'static: for x in xs {}", ⟨0, 7⟩)] : List (String × Span)).all
      (fun (source, span) => issue source == some (.parse, .expected, span)) = true := by cbv

example : issue "while (p q) {}" = some (.parse, .trailingInput, ⟨9, 10⟩) := by cbv
example : issue "while p {]" = some (.group, .mismatchedClose, ⟨9, 10⟩) := by cbv
example : issue "for r#_ in xs {}" = some (.lex, .invalidLexeme, ⟨4, 7⟩) := by cbv
example : issue "for x in xs {}; next" = some (.parse, .trailingInput, ⟨14, 15⟩) := by cbv

end Silmaril.Languages.Rust.Frontend
