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

/-! # Rust 2024 shared patterns in for-loop source fixtures -/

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
    "/*π*/ 'r#λ: for r#type(Wrap(mut r#東京,), _,) in r#in() { continue 'r#λ; break }" =
    .ok (.forPattern ⟨7, 85⟩ (some ⟨⟨⟨7, 8⟩, ⟨8, 12⟩, "r#λ"⟩, ⟨12, 13⟩⟩) ⟨14, 17⟩
      (.tupleStruct (identAt 18 24 "type" true) ⟨24, 25⟩
        [.tupleStruct (identAt 25 29 "Wrap") ⟨29, 30⟩
          [.mutIdent ⟨30, 33⟩ (identAt 34 42 "東京" true)] [⟨42, 43⟩] ⟨43, 44⟩,
         .wildcard ⟨46, 47⟩] [⟨44, 45⟩, ⟨47, 48⟩] ⟨48, 49⟩)
      ⟨50, 52⟩ (.call ⟨53, 59⟩ (pathAt 53 57 "in" true) []) ⟨60, 61⟩ ⟨84, 85⟩
      (.mk ⟨60, 85⟩ [.exprSemi ⟨62, 77⟩
        (.continueExpr ⟨62, 76⟩ ⟨62, 70⟩ ⟨⟨71, 72⟩, ⟨72, 76⟩, "r#λ"⟩)]
        (some (.unlabeledBreak ⟨78, 83⟩ ⟨78, 83⟩ none)))) := by cbv

private def fnPrefix (source : String) : Except Diagnostic (FnItem × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseFnPrefix stream.eofByte stream.trees

-- A block iterator keeps its own braces and the function returns its original suffix.
example : fnPrefix "fn f(){for _ in {xs} {break;}; for mut r#in in ys {continue}} fn g(){}" =
    .ok (⟨⟨0, 61⟩, identAt 3 4 "f", [], [], none,
      .mk ⟨6, 61⟩ [.exprSemi ⟨7, 30⟩
        (.forPattern ⟨7, 29⟩ none ⟨7, 10⟩ (.wildcard ⟨11, 12⟩) ⟨13, 15⟩
          (.block (.mk ⟨16, 20⟩ [] (some (pathAt 17 19 "xs")))) ⟨21, 22⟩ ⟨28, 29⟩
          (.mk ⟨21, 29⟩ [.exprSemi ⟨22, 28⟩ (.unlabeledBreak ⟨22, 27⟩ ⟨22, 27⟩ none)] none))]
        (some (.forPattern ⟨31, 60⟩ none ⟨31, 34⟩ (.mutIdent ⟨35, 38⟩ (identAt 39 43 "in" true))
          ⟨44, 46⟩ (pathAt 47 49 "ys") ⟨50, 51⟩ ⟨59, 60⟩
          (.mk ⟨50, 60⟩ [] (some (.unlabeledContinue ⟨51, 59⟩)))))⟩,
      [.leaf ⟨62, 64⟩ (.word "fn"), .leaf ⟨65, 66⟩ (.word "g"),
       .group .paren ⟨66, 67⟩ ⟨67, 68⟩ [], .group .brace ⟨68, 69⟩ ⟨69, 70⟩ []]) := by cbv

example : parseExpr "for r#in in xs {}" =
    .ok (.forExpr ⟨0, 17⟩ none ⟨0, 3⟩ (identAt 4 8 "in" true)
      ⟨9, 11⟩ (pathAt 12 14 "xs") ⟨15, 16⟩ ⟨16, 17⟩ (.mk ⟨15, 17⟩ [] none)) := by cbv

-- Refutability belongs to validation after source parsing.
example : parseExpr "for Some(x) in xs {}" =
    .ok (.forPattern ⟨0, 20⟩ none ⟨0, 3⟩
      (.tupleStruct (identAt 4 8 "Some") ⟨8, 9⟩ [.ident (identAt 9 10 "x")] [] ⟨10, 11⟩)
      ⟨12, 14⟩ (pathAt 15 17 "xs") ⟨18, 19⟩ ⟨19, 20⟩ (.mk ⟨18, 20⟩ [] none)) := by cbv

example : parseExpr "for _ in break 'a {}" =
    .ok (.forPattern ⟨0, 20⟩ none ⟨0, 3⟩ (.wildcard ⟨4, 5⟩) ⟨6, 8⟩
      (.breakExpr ⟨9, 17⟩ ⟨9, 14⟩ ⟨⟨15, 16⟩, ⟨16, 17⟩, "a"⟩ none)
      ⟨18, 19⟩ ⟨19, 20⟩ (.mk ⟨18, 20⟩ [] none)) := by cbv

example : parseExpr "{for _ in xs {}.m()}" =
    .ok (.block (.mk ⟨0, 20⟩ [] (some (.methodCall ⟨1, 19⟩
      (.forPattern ⟨1, 15⟩ none ⟨1, 4⟩ (.wildcard ⟨5, 6⟩) ⟨7, 9⟩
        (pathAt 10 12 "xs") ⟨13, 14⟩ ⟨14, 15⟩ (.mk ⟨13, 15⟩ [] none))
      ⟨15, 16⟩ (identAt 16 17 "m") none ⟨17, 19⟩ [])))) := by cbv

private def issue (source : String) : Option (Phase × ErrorCode × Span) :=
  match parseExpr source with
  | .error d => some (d.phase, d.code, d.span)
  | .ok _ => none

example : ([
    ("for C(,x) in xs {}", ⟨6, 7⟩),
    ("for C(x,,) in xs {}", ⟨8, 9⟩),
    ("for C(x y) in xs {}", ⟨8, 9⟩),
    ("for C(..) in xs {}", ⟨6, 7⟩),
    ("for C(Some(_) | None) in xs {}", ⟨14, 15⟩),
    ("for Some(_) | None in xs {}", ⟨12, 13⟩),
    ("for _ r#in xs {}", ⟨6, 10⟩),
    ("for C(x) xs {}", ⟨9, 11⟩),
    ("for mut _ in xs {}", ⟨8, 9⟩),
    ("for _ in {}", ⟨11, 11⟩),
    ("for _ in xs", ⟨11, 11⟩),
    ("for _ in xs [x]", ⟨12, 15⟩),
    ("{for _ in xs {} ();}", ⟨16, 18⟩),
    ("for _ in 0..2 {}", ⟨10, 11⟩),
    ("'static: for _ in xs {}", ⟨0, 7⟩)] : List (String × Span)).all
      (fun (source, span) => issue source == some (.parse, .expected, span)) = true := by cbv

example : ([
    ("for Foo::C(x) in xs {}", ⟨7, 8⟩),
    ("for C::<T>(x) in xs {}", ⟨5, 6⟩),
    ("for ::C(x) in xs {}", ⟨4, 5⟩),
    ("for <T as Tr>::C(x) in xs {}", ⟨4, 5⟩)] : List (String × Span)).all
      (fun (source, span) => issue source == some (.parse, .unsupported, span)) = true := by cbv

example : issue "for _ in xs {]" = some (.group, .mismatchedClose, ⟨13, 14⟩) := by cbv
example : issue "for _ in xs {}; next" = some (.parse, .trailingInput, ⟨14, 15⟩) := by cbv

end Silmaril.Languages.Rust.Frontend
