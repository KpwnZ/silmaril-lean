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

/-! # Rust 2024 initialized local pattern statement fixtures -/

namespace Silmaril.Languages.Rust.Frontend

set_option maxRecDepth 4096

private def identAt (start stop : Nat) (text : String) (raw := false) : Ident :=
  ⟨⟨start, stop⟩, text, raw⟩

private def pathAt (start stop : Nat) (text : String) (raw := false) : Expr :=
  .path ⟨start, stop⟩ (identAt start stop text raw) []

example : parseExpr
    "/*π*/{ let r#type(Wrap(mut r#東京,), _,) /*eq*/ = *r#in.m(); let _ = {x}; r#東京 }" =
    .ok (.block (.mk ⟨6, 87⟩ [
      .letPattern ⟨8, 63⟩ ⟨8, 11⟩
        (.tupleStruct (identAt 12 18 "type" true) ⟨18, 19⟩
          [.tupleStruct (identAt 19 23 "Wrap") ⟨23, 24⟩
            [.mutIdent ⟨24, 27⟩ (identAt 28 36 "東京" true)] [⟨36, 37⟩] ⟨37, 38⟩,
           .wildcard ⟨40, 41⟩] [⟨38, 39⟩, ⟨41, 42⟩] ⟨42, 43⟩)
        ⟨51, 52⟩ (.deref ⟨53, 62⟩ (.methodCall ⟨54, 62⟩ (pathAt 54 58 "in" true) ⟨58, 59⟩
          (identAt 59 60 "m") none ⟨60, 62⟩ [])) ⟨62, 63⟩,
      .letPattern ⟨64, 76⟩ ⟨64, 67⟩ (.wildcard ⟨68, 69⟩) ⟨70, 71⟩
        (.block (.mk ⟨72, 75⟩ [] (some (pathAt 73 74 "x")))) ⟨75, 76⟩]
      (some (pathAt 77 85 "東京" true)))) := by cbv

private def fnPrefix (source : String) : Except Diagnostic (FnItem × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseFnPrefix stream.eofByte stream.trees

-- Both kinds of legacy name keep their binder and annotation. The new statement
-- uses the shared assignment expression and leaves the tail and siblings available.
example : fnPrefix "fn f(){let x:T=y;let mut r#let: U=z;let _=x=y; x} fn g(){}" =
    .ok (⟨⟨0, 49⟩, identAt 3 4 "f", [], [], none,
      .mk ⟨6, 49⟩ [
        .letBind ⟨7, 17⟩ ⟨⟨11, 12⟩, identAt 11 12 "x", .immutable⟩
          (some (.path ⟨13, 14⟩ (identAt 13 14 "T") [])) (pathAt 15 16 "y"),
        .letBind ⟨17, 36⟩ ⟨⟨21, 30⟩, identAt 25 30 "let" true, .mutable⟩
          (some (.path ⟨32, 33⟩ (identAt 32 33 "U") [])) (pathAt 34 35 "z"),
        .letPattern ⟨36, 46⟩ ⟨36, 39⟩ (.wildcard ⟨40, 41⟩) ⟨41, 42⟩
          (.assign ⟨42, 45⟩ (pathAt 42 43 "x") (pathAt 44 45 "y")) ⟨45, 46⟩]
        (some (pathAt 47 48 "x"))⟩,
      [.leaf ⟨50, 52⟩ (.word "fn"), .leaf ⟨53, 54⟩ (.word "g"),
       .group .paren ⟨54, 55⟩ ⟨55, 56⟩ [], .group .brace ⟨56, 57⟩ ⟨57, 58⟩ []]) := by cbv

-- A semicolon-terminated local pattern is a statement even when it is last.
example : parseExpr "{let Some(x) = y;}" =
    .ok (.block (.mk ⟨0, 18⟩ [.letPattern ⟨1, 17⟩ ⟨1, 4⟩
      (.tupleStruct (identAt 5 9 "Some") ⟨9, 10⟩ [.ident (identAt 10 11 "x")] [] ⟨11, 12⟩)
      ⟨13, 14⟩ (pathAt 15 16 "y") ⟨16, 17⟩] none)) := by cbv

example : parseExpr "{let _=x;;()}" =
    .ok (.block (.mk ⟨0, 13⟩ [
      .letPattern ⟨1, 9⟩ ⟨1, 4⟩ (.wildcard ⟨5, 6⟩) ⟨6, 7⟩ (pathAt 7 8 "x") ⟨8, 9⟩,
      .empty ⟨9, 10⟩] (some (.unit ⟨10, 12⟩)))) := by cbv

private def issue (source : String) : Option (Phase × ErrorCode × Span) :=
  match parseExpr source with
  | .error d => some (d.phase, d.code, d.span)
  | .ok _ => none

example : ([
    ("{let = x;}", ⟨5, 6⟩),
    ("{let mut _ = x;}", ⟨9, 10⟩),
    ("{let ref x = y;}", ⟨5, 8⟩),
    ("{let C(,x) = y;}", ⟨7, 8⟩),
    ("{let C(x,,) = y;}", ⟨9, 10⟩),
    ("{let C(x y) = z;}", ⟨9, 10⟩),
    ("{let C(..) = y;}", ⟨7, 8⟩),
    ("{let (x,y) = z;}", ⟨5, 10⟩),
    ("{let C {x} = y;}", ⟨7, 10⟩),
    ("{let Some(_) | None = y;}", ⟨13, 14⟩),
    ("{let C(Some(_) | None) = y;}", ⟨15, 16⟩),
    ("{let x @ _ = y;}", ⟨7, 8⟩),
    ("{let C(x) y;}", ⟨10, 11⟩),
    ("{let C(x) == y;}", ⟨10, 11⟩),
    ("{let C(x) => y;}", ⟨10, 11⟩),
    ("{let _ = ;}", ⟨9, 10⟩),
    ("{let _ = y}", ⟨10, 10⟩),
    ("{let _ = {x} y}", ⟨13, 14⟩),
    ("{let Some(x) = y else {};}", ⟨17, 21⟩),
    ("{let x = y else {};}", ⟨11, 15⟩),
    ("{let _;}", ⟨6, 7⟩),
    ("{let mut x:T;}", ⟨12, 13⟩),
    ("let _ = y;", ⟨0, 3⟩)] : List (String × Span)).all
      (fun (source, span) => issue source == some (.parse, .expected, span)) = true := by cbv

example : ([
    ("{let _: T = x;}", ⟨6, 7⟩),
    ("{let C(x): T = y;}", ⟨9, 10⟩),
    ("{let C(x):T;}", ⟨9, 10⟩),
    ("{let Foo::C(x) = y;}", ⟨8, 9⟩),
    ("{let C::<T>(x) = y;}", ⟨6, 7⟩),
    ("{let ::C(x) = y;}", ⟨5, 6⟩)] : List (String × Span)).all
      (fun (source, span) => issue source == some (.parse, .unsupported, span)) = true := by cbv

example : issue "{let r#_ = y;}" = some (.lex, .invalidLexeme, ⟨5, 8⟩) := by cbv
example : issue "{let C(x] = y;}" = some (.group, .mismatchedClose, ⟨8, 9⟩) := by cbv

end Silmaril.Languages.Rust.Frontend
