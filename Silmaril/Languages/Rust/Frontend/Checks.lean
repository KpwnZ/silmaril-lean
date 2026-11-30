module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Syntax.Fixtures
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
meta import Silmaril.Languages.Rust.Frontend.Defs
meta import Silmaril.Languages.Rust.Grammar.Defs
meta import Silmaril.Languages.Rust.Source.Defs
meta import Silmaril.Languages.Rust.Syntax.Defs
meta import Silmaril.Languages.Rust.Token.Defs

/-! Kernel-checked reductions from source strings to ASTs and diagnostics.
`cbv` uses the scanner's recursion equations to reduce concrete inputs. -/

namespace Silmaril.Languages.Rust.Frontend

example : parseExpr "&x" = .ok Fixtures.sharedBorrow := by cbv
example : parseExpr "&mut *p" = .ok Fixtures.mutableBorrow := by cbv
example : parseExpr "*p" = .ok Fixtures.readDeref := by cbv
example : parseExpr "*p = y" = .ok Fixtures.assignDeref := by cbv

example : parseExpr "{ let mut x = 0; let p = &mut x; *p = 1; *p }" =
    .ok (.block Fixtures.borrowWriteRead) := by cbv

example : parseExpr "{ id(x); }" = .ok (.block Fixtures.callStatement) := by cbv
example : parseExpr "{ id(x) }" = .ok (.block Fixtures.callTail) := by cbv
example : parseExpr "{ ; () }" =
    .ok (.block ⟨⟨0, 8⟩, [.empty ⟨2, 3⟩], some (.unit ⟨4, 6⟩)⟩) := by cbv

private def identitySource := "fn id<T>(x: T) -> T { x }"

example : parseFile identitySource = .ok ⟨⟨0, 25⟩, [Fixtures.genericIdentity]⟩ := by cbv

example : (parseFile "fn f<T, r#gen,>() {} fn g<>() {} fn h() {}").map
    (fun file => file.items.map FnItem.typeParams) =
    .ok [[⟨⟨5, 6⟩, "T", false⟩, ⟨⟨8, 13⟩, "gen", true⟩], [], []] := by cbv

example : parseExpr "(id::<T>)(x,)" = .ok Fixtures.explicitInstantiation := by cbv

example :
    (match parseFile (identitySource ++ "\nfn use_id(x: u8) -> u8 { id::<u8>(x) }\n") with
    | .ok ⟨fileSpan, [id, useId]⟩ => some (fileSpan, id, useId.name, useId.body.tail)
    | _ => none) =
    some (⟨0, 65⟩, Fixtures.genericIdentity, ⟨⟨29, 35⟩, "use_id", false⟩,
      some (.call ⟨51, 62⟩
        (.path ⟨51, 59⟩ ⟨⟨51, 53⟩, "id", false⟩ [.path ⟨56, 58⟩ ⟨⟨56, 58⟩, "u8", false⟩ []])
        [.path ⟨60, 61⟩ ⟨⟨60, 61⟩, "x", false⟩ []])) := by cbv

-- The block and call groups survive trivia removal, and spans count UTF-8 bytes.
example : parseExpr "{ /*é/*🦀*/x*/ (id)(x) } //λ" =
    .ok (.block ⟨⟨0, 27⟩, [], some (.call ⟨18, 25⟩
      (.paren ⟨18, 22⟩ (.path ⟨19, 21⟩ ⟨⟨19, 21⟩, "id", false⟩ []))
      [.path ⟨23, 24⟩ ⟨⟨23, 24⟩, "x", false⟩ []])⟩) := by cbv

example : parseExpr "/*é*/ r#gen" = .ok (.path ⟨7, 12⟩ ⟨⟨7, 12⟩, "gen", true⟩ []) := by cbv

private def pathAt (start stop : Nat) (name : String) : Expr :=
  let span : Span := ⟨start, stop⟩
  .path span ⟨span, name, false⟩ []

example :
    (match parseFile "fn update(cell: &Cell<u8>, v: u8) -> u8 { cell.set(v); cell.get() }" with
    | .ok ⟨_, [item]⟩ => some item.body
    | _ => none) =
    some (.mk ⟨40, 67⟩
      [.exprSemi ⟨42, 54⟩ (.methodCall ⟨42, 53⟩ (pathAt 42 46 "cell")
        ⟨46, 47⟩ ⟨⟨47, 50⟩, "set", false⟩ none ⟨50, 53⟩ [pathAt 51 52 "v"])]
      (some (.methodCall ⟨55, 65⟩ (pathAt 55 59 "cell")
        ⟨59, 60⟩ ⟨⟨60, 63⟩, "get", false⟩ none ⟨63, 65⟩ []))) := by cbv

example : parseExpr "f(x).m::<T>(y).n()" =
    .ok (.methodCall ⟨0, 18⟩
      (.methodCall ⟨0, 14⟩ (.call ⟨0, 4⟩ (pathAt 0 1 "f") [pathAt 2 3 "x"])
        ⟨4, 5⟩ ⟨⟨5, 6⟩, "m", false⟩ (some (⟨6, 11⟩, [.path ⟨9, 10⟩ ⟨⟨9, 10⟩, "T", false⟩ []]))
        ⟨11, 14⟩ [pathAt 12 13 "y"])
      ⟨14, 15⟩ ⟨⟨15, 16⟩, "n", false⟩ none ⟨16, 18⟩ []) := by cbv

example : parseExpr "/*é*/ ({ { cell } }).r#gen::<T,&U,>(x,y,)(z)" =
    .ok (.call ⟨7, 45⟩
      (.methodCall ⟨7, 42⟩
        (.paren ⟨7, 21⟩ (.block ⟨⟨8, 20⟩, [], some (.block ⟨⟨10, 18⟩, [],
          some (pathAt 12 16 "cell")⟩)⟩))
        ⟨21, 22⟩ ⟨⟨22, 27⟩, "gen", true⟩
        (some (⟨27, 36⟩, [.path ⟨30, 31⟩ ⟨⟨30, 31⟩, "T", false⟩ [],
          .ref ⟨32, 34⟩ none .immutable (.path ⟨33, 34⟩ ⟨⟨33, 34⟩, "U", false⟩ [])]))
        ⟨36, 42⟩ [pathAt 37 38 "x", pathAt 39 40 "y"])
      [pathAt 43 44 "z"]) := by cbv

example : parseExpr "{ { cell }.set(v); cell.get() }" =
    .ok (.block ⟨⟨0, 31⟩,
      [.exprSemi ⟨2, 18⟩ (.methodCall ⟨2, 17⟩ (.block ⟨⟨2, 10⟩, [], some (pathAt 4 8 "cell")⟩)
        ⟨10, 11⟩ ⟨⟨11, 14⟩, "set", false⟩ none ⟨14, 17⟩ [pathAt 15 16 "v"])],
      some (.methodCall ⟨19, 29⟩ (pathAt 19 23 "cell")
        ⟨23, 24⟩ ⟨⟨24, 27⟩, "get", false⟩ none ⟨27, 29⟩ [])⟩) := by cbv

example : parseExpr "x = y = *cell.get()" =
    .ok (.assign ⟨0, 19⟩ (pathAt 0 1 "x") (.assign ⟨4, 19⟩ (pathAt 4 5 "y")
      (.deref ⟨8, 19⟩ (.methodCall ⟨9, 19⟩ (pathAt 9 13 "cell")
        ⟨13, 14⟩ ⟨⟨14, 17⟩, "get", false⟩ none ⟨17, 19⟩ [])))) := by cbv

example : parseExpr "cell.m::<>()" =
    .ok (.methodCall ⟨0, 12⟩ (pathAt 0 4 "cell")
      ⟨4, 5⟩ ⟨⟨5, 6⟩, "m", false⟩ (some (⟨6, 10⟩, [])) ⟨10, 12⟩ []) := by cbv

private def issue {α : Type} (result : Except Diagnostic α) :
    Option (Phase × ErrorCode × Span × Option Span) :=
  match result with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span, d.relatedSpan)

#guard ["a", "_", "static"].all fun name =>
  match parseFile ("fn f(x: &'" ++ name ++ " ()) {}") with
  | .ok ⟨_, [item]⟩ =>
    match item.params with
    | [⟨_, _, .ref _ (some lifetime) .immutable (.unit _)⟩] =>
      decide (lifetime = ⟨⟨9, 10 + name.utf8ByteSize⟩, name⟩)
    | _ => false
  | _ => false

-- Preserve source spelling across nested references and retain the raw marker.
#guard match parseFile "fn f(x: &'é&'r#東京9 mut (), y: &'é ()) -> &'r#gen&'r#static () {}" with
  | .ok ⟨_, [item]⟩ =>
    match item.params.map Param.ty, item.returnTy with
    | [.ref ⟨8, 30⟩ (some ⟨⟨9, 12⟩, "é"⟩) .immutable
        (.ref ⟨12, 30⟩ (some ⟨⟨13, 23⟩, "r#東京9"⟩) .mutable (.unit ⟨28, 30⟩)),
       .ref ⟨35, 43⟩ (some ⟨⟨36, 40⟩, "é"⟩) .immutable (.unit ⟨41, 43⟩)],
      some (.ref ⟨48, 68⟩ (some ⟨⟨49, 55⟩, "r#gen"⟩) .immutable
        (.ref ⟨55, 68⟩ (some ⟨⟨56, 65⟩, "r#static"⟩) .immutable (.unit ⟨66, 68⟩))) => true
    | _, _ => false
  | _ => false

-- Inspect the actual lexer/group output as well as the type-prefix parser's suffix.
#guard match (tokenize "&'r#λ (), next").bind (fun stream =>
    Grammar.parseTyPrefix stream.eofByte stream.trees) with
  | .ok (.ref ⟨0, 9⟩ (some ⟨⟨1, 6⟩, "r#λ"⟩) .immutable (.unit ⟨7, 9⟩),
      [.leaf ⟨9, 10⟩ (.punct ',' .alone), .leaf ⟨11, 15⟩ (.word "next")]) => true
  | _ => false

#guard match (tokenize "&'r#λ").map (fun stream : TokenStream => stream.trees) with
  | .ok [.leaf ⟨0, 1⟩ (.punct '&' .alone), .leaf ⟨1, 2⟩ (.punct '\'' .joint),
      .leaf ⟨2, 6⟩ (.word "r#λ")] => true
  | _ => false

-- Ordinary keywords are lifetime tokens, and the reference grammar rejects them.
#guard ["'gen", "'Self"].all fun lifetime =>
  issue (parseFile ("fn f(x: &" ++ lifetime ++ " ()) {}")) ==
    some (.parse, .expected, ⟨9, 10⟩, none)

-- A double quote starts a separate token. A closing apostrophe belongs to the
-- character literal path, including the malformed multi-character candidates.
#guard issue (parseFile "fn f(x: &'λ\"q\") {}") = some (.parse, .expected, ⟨12, 15⟩, none)
example : issue (parseFile "fn f(x: &'λ' ()) {}") =
    some (.parse, .expected, ⟨9, 13⟩, none) := by cbv
#guard issue (parseFile "fn f(x: &'λx' ()) {}") = some (.lex, .invalidLexeme, ⟨9, 14⟩, none)
#guard issue (parseFile "fn f(x: &'r#λ' ()) {}") = some (.lex, .invalidLexeme, ⟨9, 15⟩, none)

#guard ["'r#", "'r##λ"].all fun spelling =>
  issue (parseFile ("fn f(x: &" ++ spelling ++ " ()) {}")) ==
    some (.lex, .unsupported, ⟨9, 12⟩, none)
#guard issue (parseFile "fn f(x: &'λ#tail ()) {}") = some (.lex, .unsupported, ⟨9, 13⟩, none)
example : issue (parseFile "fn f(x: &'r#_ ()) {}") =
    some (.lex, .invalidLexeme, ⟨9, 13⟩, none) := by cbv

-- The shared token spelling also occurs in labels. The source AST has no loop labels.
#guard issue (parseFile "fn f() { 'r#λ: loop {} }") = some (.parse, .expected, ⟨9, 10⟩, none)

-- Lexing reports its error before the unmatched delimiter reaches grouping.
example : issue (parseExpr ") /*🦀") =
    some (.lex, .unterminatedComment, ⟨2, 8⟩, none) := by cbv
example : issue (parseFile "fn r#self() {}") =
    some (.lex, .invalidLexeme, ⟨3, 9⟩, none) := by cbv

example : issue (parseExpr "/*é*/{)") =
    some (.group, .mismatchedClose, ⟨7, 8⟩, some ⟨6, 7⟩) := by cbv
example : issue (parseFile "({ //é\r\n") =
    some (.group, .unclosedGroup, ⟨9, 9⟩, some ⟨1, 2⟩) := by cbv

example : issue (parseFile "fn gen() {}") = some (.parse, .expected, ⟨3, 6⟩, none) := by cbv
example : issue (parseFile "fn f<gen>() {}") = some (.parse, .expected, ⟨5, 8⟩, none) := by cbv
example : issue (parseFile "fn f<T, r#T>() {}") = some (.parse, .expected, ⟨8, 11⟩, none) := by cbv

-- Canonically equivalent spellings stay distinct in the AST and duplicate check.
#guard match parseFile "fn r#東京(é: T, é: T) { é }" with
  | .ok ⟨⟨0, 34⟩, [item]⟩ =>
    decide (item.name = ⟨⟨3, 11⟩, "東京", true⟩ ∧
      item.params.map (·.binder.name) = [⟨⟨12, 14⟩, "é", false⟩, ⟨⟨19, 22⟩, "é", false⟩]) &&
    match item.body.tail with
    | some (.path ⟨29, 32⟩ ⟨⟨29, 32⟩, "é", false⟩ []) => true
    | _ => false
  | _ => false

#guard issue (parseFile "fn f(é: T, r#é: T) {}") =
  some (.parse, .expected, ⟨12, 16⟩, none)

#guard match parseExpr "genλ" with
  | .ok (.path ⟨0, 5⟩ ⟨⟨0, 5⟩, "genλ", false⟩ []) => true
  | _ => false

example : issue (parseFile "fn _() {}") = some (.parse, .expected, ⟨3, 4⟩, none) := by cbv
#guard issue (parseFile "fn λ#tag() {}") = some (.lex, .unsupported, ⟨3, 6⟩, none)
#guard issue (parseFile "fn ́x() {}") = some (.lex, .unsupported, ⟨3, 5⟩, none)
#guard issue (parseFile "fn r#́x() {}") = some (.lex, .unsupported, ⟨3, 7⟩, none)

-- Trivia breaks punctuation adjacency even though grouping discards it.
example : issue (parseExpr "id:/*é*/:<T>") = some (.parse, .trailingInput, ⟨2, 3⟩, none) := by cbv
example : issue (parseFile "fn f() -/*é*/> T {}") = some (.parse, .expected, ⟨7, 8⟩, none) := by cbv
example : issue (parseFile "fn f() {} tail") = some (.parse, .trailingInput, ⟨10, 14⟩, none) := by cbv

-- EOF diagnostics use the physical source end or the current group's closing byte.
example : issue (parseFile "fn f() //λ") = some (.parse, .expected, ⟨11, 11⟩, none) := by cbv
example : issue (parseExpr "{ let x = y /*é*/ }") =
    some (.parse, .expected, ⟨19, 19⟩, none) := by cbv

example : parseExpr "cell.get //λ" =
    .error ⟨.parse, .expected, ⟨13, 13⟩, none, "expected method argument group"⟩ := by cbv
example : parseExpr "cell.field.get()" =
    .error ⟨.parse, .expected, ⟨10, 11⟩, none, "expected method argument group"⟩ := by cbv
example : parseExpr "cell.set::<T U>(v)" =
    .error ⟨.parse, .expected, ⟨13, 14⟩, none, "expected , or >"⟩ := by cbv
example : parseExpr "cell.set::<T>(x y)" =
    .error ⟨.parse, .expected, ⟨16, 17⟩, none, "expected ,"⟩ := by cbv
example : parseExpr "cell.m: :<T>()" =
    .error ⟨.parse, .expected, ⟨6, 7⟩, none, "expected method argument group"⟩ := by cbv
example : issue (parseExpr "cell..get()") =
    some (.parse, .trailingInput, ⟨4, 5⟩, none) := by cbv

end Silmaril.Languages.Rust.Frontend
