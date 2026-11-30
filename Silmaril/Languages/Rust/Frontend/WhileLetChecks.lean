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

/-! # Rust 2024 while-let and pattern prefix fixtures -/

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

example : parseExpr
    "/*π*/ 'r#gen: while let r#type(Some(r#東京,), _, mut v,) = *p.m() { continue 'r#gen; break }" =
    .ok (.whileLet ⟨7, 95⟩ (some ⟨⟨⟨7, 8⟩, ⟨8, 13⟩, "r#gen"⟩, ⟨13, 14⟩⟩) ⟨15, 20⟩ ⟨21, 24⟩
      (.tupleStruct (identAt 25 31 "type" true) ⟨31, 32⟩
        [.tupleStruct (identAt 32 36 "Some") ⟨36, 37⟩
          [.ident (identAt 37 45 "東京" true)] [⟨45, 46⟩] ⟨46, 47⟩,
         .wildcard ⟨49, 50⟩, .mutIdent ⟨52, 55⟩ (identAt 56 57 "v")]
        [⟨47, 48⟩, ⟨50, 51⟩, ⟨57, 58⟩] ⟨58, 59⟩) ⟨60, 61⟩
      (.deref ⟨62, 68⟩ (.methodCall ⟨63, 68⟩ (pathAt 63 64 "p") ⟨64, 65⟩
        (identAt 65 66 "m") none ⟨66, 68⟩ []))
      ⟨69, 70⟩ ⟨94, 95⟩ (.mk ⟨69, 95⟩
        [.exprSemi ⟨71, 87⟩
          (.continueExpr ⟨71, 86⟩ ⟨71, 79⟩ ⟨⟨80, 81⟩, ⟨81, 86⟩, "r#gen"⟩)]
        (some (.unlabeledBreak ⟨88, 93⟩ ⟨88, 93⟩ none)))) := by cbv

private def patternPrefix (source : String) : Except Diagnostic (Pattern × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.Parser.patternPrefix stream.eofByte stream.trees

example : patternPrefix "Some(_, 空(),), next" =
    .ok (.tupleStruct (identAt 0 4 "Some") ⟨4, 5⟩
      [.wildcard ⟨5, 6⟩, .tupleStruct (identAt 8 11 "空") ⟨11, 12⟩ [] [] ⟨12, 13⟩]
      [⟨6, 7⟩, ⟨13, 14⟩] ⟨14, 15⟩,
      [.leaf ⟨15, 16⟩ (.punct ',' .alone), .leaf ⟨17, 21⟩ (.word "next")]) := by cbv

example : (patternPrefix "mut 名 = next").map (fun result => result.1.span) =
    .ok ⟨0, 7⟩ := by cbv

private def fnPrefix (source : String) : Except Diagnostic (FnItem × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseFnPrefix stream.eofByte stream.trees

-- A block scrutinee has its own braces. The first loop is a statement and the second is the tail.
example : fnPrefix "fn f(){while let _ = {x} {break;}; while let K = y {continue}} fn g(){}" =
    .ok (⟨⟨0, 62⟩, identAt 3 4 "f", [], [], none,
      .mk ⟨6, 62⟩ [.exprSemi ⟨7, 34⟩
        (.whileLet ⟨7, 33⟩ none ⟨7, 12⟩ ⟨13, 16⟩ (.wildcard ⟨17, 18⟩) ⟨19, 20⟩
          (.block (.mk ⟨21, 24⟩ [] (some (pathAt 22 23 "x")))) ⟨25, 26⟩ ⟨32, 33⟩
          (.mk ⟨25, 33⟩ [.exprSemi ⟨26, 32⟩ (.unlabeledBreak ⟨26, 31⟩ ⟨26, 31⟩ none)] none))]
        (some (.whileLet ⟨35, 61⟩ none ⟨35, 40⟩ ⟨41, 44⟩ (.ident (identAt 45 46 "K"))
          ⟨47, 48⟩ (pathAt 49 50 "y") ⟨51, 52⟩ ⟨60, 61⟩
          (.mk ⟨51, 61⟩ [] (some (.unlabeledContinue ⟨52, 60⟩)))))⟩,
      [.leaf ⟨63, 65⟩ (.word "fn"), .leaf ⟨66, 67⟩ (.word "g"),
       .group .paren ⟨67, 68⟩ ⟨68, 69⟩ [], .group .brace ⟨69, 70⟩ ⟨70, 71⟩ []]) := by cbv

example : parseExpr "while let _ = break {}" =
    .ok (.whileLet ⟨0, 22⟩ none ⟨0, 5⟩ ⟨6, 9⟩ (.wildcard ⟨10, 11⟩) ⟨12, 13⟩
      (.unlabeledBreak ⟨14, 19⟩ ⟨14, 19⟩ none) ⟨20, 21⟩ ⟨21, 22⟩ (.mk ⟨20, 22⟩ [] none)) := by cbv

example : parseExpr "while let _ = (break {}) {}" =
    .ok (.whileLet ⟨0, 27⟩ none ⟨0, 5⟩ ⟨6, 9⟩ (.wildcard ⟨10, 11⟩) ⟨12, 13⟩
      (.paren ⟨14, 24⟩ (.unlabeledBreak ⟨15, 23⟩ ⟨15, 20⟩ (some (.block (.mk ⟨21, 23⟩ [] none)))))
      ⟨25, 26⟩ ⟨26, 27⟩ (.mk ⟨25, 27⟩ [] none)) := by cbv

example : parseExpr "while let x = (x = y) {}" =
    .ok (.whileLet ⟨0, 24⟩ none ⟨0, 5⟩ ⟨6, 9⟩ (.ident (identAt 10 11 "x")) ⟨12, 13⟩
      (.paren ⟨14, 21⟩ (.assign ⟨15, 20⟩ (pathAt 15 16 "x") (pathAt 19 20 "y")))
      ⟨22, 23⟩ ⟨23, 24⟩ (.mk ⟨22, 24⟩ [] none)) := by cbv

example : parseExpr "{while let Some(x) = y {}.m()}" =
    .ok (.block (.mk ⟨0, 30⟩ [] (some (.methodCall ⟨1, 29⟩
      (.whileLet ⟨1, 25⟩ none ⟨1, 6⟩ ⟨7, 10⟩
        (.tupleStruct (identAt 11 15 "Some") ⟨15, 16⟩ [.ident (identAt 16 17 "x")] [] ⟨17, 18⟩)
        ⟨19, 20⟩ (pathAt 21 22 "y") ⟨23, 24⟩ ⟨24, 25⟩ (.mk ⟨23, 25⟩ [] none))
      ⟨25, 26⟩ (identAt 26 27 "m") none ⟨27, 29⟩ [])))) := by cbv

example : parseExpr "while r#let {continue}" =
    .ok (.whileExpr ⟨0, 22⟩ none ⟨0, 5⟩ (pathAt 6 11 "let" true)
      ⟨12, 13⟩ ⟨21, 22⟩ (.mk ⟨12, 22⟩ [] (some (.unlabeledContinue ⟨13, 21⟩)))) := by cbv

private def issue {α : Type} (result : Except Diagnostic α) : Option (Phase × ErrorCode × Span) :=
  match result with
  | .error d => some (d.phase, d.code, d.span)
  | .ok _ => none

example : ([
    ("while let = x {}", ⟨10, 11⟩),
    ("while let mut _ = x {}", ⟨14, 15⟩),
    ("while let ref x = y {}", ⟨10, 13⟩),
    ("while let Some(,x) = y {}", ⟨15, 16⟩),
    ("while let C(x,,) = y {}", ⟨14, 15⟩),
    ("while let C(x y) = z {}", ⟨14, 15⟩),
    ("while let C(..) = y {}", ⟨12, 13⟩),
    ("while let (x,y) = z {}", ⟨10, 15⟩),
    ("while let C {x} = y {}", ⟨12, 15⟩),
    ("while let _|None = y {}", ⟨11, 12⟩),
    ("while let Some(_) | None = y {}", ⟨18, 19⟩),
    ("while let whole @ C(_) = y {}", ⟨16, 17⟩),
    ("while let Some(x) == y {}", ⟨18, 19⟩),
    ("while let Some(x) => y {}", ⟨18, 19⟩),
    ("while let Some(x) y {}", ⟨18, 19⟩),
    ("while let _ =", ⟨13, 13⟩),
    ("while let _ = y", ⟨15, 15⟩),
    ("while let _ = {}", ⟨16, 16⟩),
    ("while let _ = y = x {}", ⟨16, 17⟩),
    ("while let _ = y && let _ = x {}", ⟨16, 17⟩),
    ("while let _ = y || p {}", ⟨16, 17⟩),
    ("while let _ = y else {}", ⟨16, 20⟩),
    ("while let _ = y []", ⟨16, 18⟩),
    ("{while let _ = y {} ();}", ⟨20, 22⟩)] : List (String × Span)).all
      (fun (source, span) => issue (parseExpr source) == some (.parse, .expected, span)) = true := by cbv

example : ([
    ("while let Foo::C(x) = y {}", ⟨13, 14⟩),
    ("while let C::<T>(x) = y {}", ⟨11, 12⟩),
    ("while let ::C(x) = y {}", ⟨10, 11⟩),
    ("while let <T as Tr>::C(x) = y {}", ⟨10, 11⟩)] : List (String × Span)).all
      (fun (source, span) => issue (parseExpr source) == some (.parse, .unsupported, span)) = true := by cbv

example : issue (patternPrefix "Some::Other(_) = x") = some (.parse, .unsupported, ⟨4, 5⟩) := by cbv
example : issue (patternPrefix "Some(Foo::Other(_)) = x") = some (.parse, .unsupported, ⟨8, 9⟩) := by cbv
example : issue (parseExpr "while let _ = y {]") = some (.group, .mismatchedClose, ⟨17, 18⟩) := by cbv
example : issue (parseExpr "while let r#_ = y {}") = some (.lex, .invalidLexeme, ⟨10, 13⟩) := by cbv
example : issue (parseExpr "while let _ = y {}; next") = some (.parse, .trailingInput, ⟨18, 19⟩) := by cbv

end Silmaril.Languages.Rust.Frontend
