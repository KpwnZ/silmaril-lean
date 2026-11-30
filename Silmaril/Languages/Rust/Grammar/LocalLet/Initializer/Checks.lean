module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Languages.Rust.Grammar.LocalLet.Initializer.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

/-! # Checked local initializer and grouped EOF boundaries -/

namespace Silmaril.Languages.Rust.Grammar

set_option maxRecDepth 4096

private def identAt (span : Span) (text : String) (raw := false) : Ident :=
  ⟨span, text, raw⟩

private def wordAt (start stop : Nat) (text : String) : TokenTree :=
  .leaf ⟨start, stop⟩ (.word text)

private def punctAt (start : Nat) (ch : Char) (spacing := Spacing.alone) : TokenTree :=
  .leaf ⟨start, start + 1⟩ (.punct ch spacing)

private def pathAt (span : Span) (text : String) (raw := false) : Expr :=
  .path span (identAt span text raw) []

private def initTokens : List TokenTree :=
  [punctAt 21 '&' .joint, punctAt 22 '&', wordAt 23 26 "mut", wordAt 27 30 "raw"]

private def initializer : Expr :=
  .borrow ⟨21, 30⟩ .immutable (.borrow ⟨22, 30⟩ .mutable (pathAt ⟨27, 30⟩ "raw"))

private theorem initializerDerives (suffix : List TokenTree) :
    LetInitializerPrefix (initTokens ++ punctAt 30 ';' :: suffix)
      initializer (punctAt 30 ';' :: suffix) 3 :=
  .shared (.mutable (.named (.plain (by decide) (by decide) (by decide) (by decide))))

example (eof : Nat) (suffix : List TokenTree) :
    Parser.localLetInitPrefix 5 eof (initTokens ++ punctAt 30 ';' :: suffix) =
      .ok (initializer, punctAt 30 ';' :: suffix) :=
  (localLetInitPrefix_iff (initializerDerives suffix)).mpr ⟨by decide, rfl, rfl⟩

example (eof : Nat) (suffix rest : List TokenTree) (expr : Expr) :
    Parser.localLetInitPrefix 4 eof (initTokens ++ punctAt 30 ';' :: suffix) ≠ .ok (expr, rest) := by
  intro success
  have h := (localLetInitPrefix_iff (initializerDerives suffix)).mp success
  omega

private def letTokens : List TokenTree :=
  [wordAt 1 4 "let", wordAt 5 8 "mut", wordAt 9 13 "r#λ", punctAt 13 ':',
    punctAt 15 '&', .group .paren ⟨16, 17⟩ ⟨17, 18⟩ [], punctAt 19 '='] ++
    initTokens ++ [punctAt 30 ';']

private def binderName : Ident := identAt ⟨9, 13⟩ "λ" true
private def pattern : Pattern := .mutIdent ⟨5, 8⟩ binderName
private def letStmt : Stmt :=
  .letBind ⟨1, 31⟩ ⟨⟨5, 13⟩, binderName, .mutable⟩
    (some (.ref ⟨15, 18⟩ none .immutable (.unit ⟨16, 18⟩))) initializer

private theorem letDerives (fuel : Nat) (enough : 5 ≤ fuel) (suffix : List TokenTree) :
    CheckedInitializedLet fuel 31 (letTokens ++ suffix) pattern letStmt suffix := by
  have standalone : LetEquals (punctAt 19 '=' :: initTokens ++ punctAt 30 ';' :: suffix)
      ⟨19, 20⟩ (initTokens ++ punctAt 30 ';' :: suffix) := .equals (by intro fused; cases fused)
  refine .statement
    (.mutIdent (.raw (by decide) (by decide) (by decide) (by decide)) ?_)
    (.written (.colon ?_) ⟨rfl, 2, .sharedRef (.unit standalone), by omega⟩)
    standalone ⟨3, initializerDerives suffix, enough⟩ (.named (.mutIdent _ _))
  · intro bad
    cases bad with
    | separator sep => cases sep
  · rintro ⟨_, _, sep⟩
    cases sep

example (suffix : List TokenTree) :
    Parser.initializedLetPrefix 5 31 (letTokens ++ suffix) = .ok (letStmt, suffix) :=
  checkedInitializedLetPrefix_complete (letDerives 5 (by decide) suffix) (by decide)

example (suffix : List TokenTree) (stmt : Stmt) (rest : List TokenTree)
    (parsed : Parser.initializedLetPrefix 5 31 (letTokens ++ suffix) = .ok (stmt, rest)) :
    CheckedInitializedLet 5 31 (letTokens ++ suffix) pattern stmt rest := by
  have scope : BorrowInitializedLet 5 31 (fun _ => True) (letTokens ++ suffix)
      pattern letStmt suffix := by
    cases letDerives 5 (by decide) suffix with
    | statement p ty eq expr ast =>
      obtain ⟨depth, init, _⟩ := expr
      exact .statement p ty eq ⟨depth, init, trivial⟩ ast
  exact (checkedInitializedLetPrefix_iff scope (by decide)).mp parsed

private def braced : Expr := .block (.mk ⟨0, 32⟩ [letStmt] none)

example : parseExprTrees 32 [.group .brace ⟨0, 1⟩ ⟨31, 32⟩ letTokens] = .ok braced :=
  (groupedInitializedLet_iff (letDerives _ (by decide) []) (by decide)).mpr rfl

example : ((lex "{let mut r#λ: &() = &&mut raw;}").bind group) =
    .ok ⟨.rust2024V1, 32, [.group .brace ⟨0, 1⟩ ⟨31, 32⟩ letTokens]⟩ := by cbv

example : Frontend.parseExpr "{let mut r#λ: &() = &&mut raw;}" = .ok braced := by cbv

private def letPrefix (source : String) : Except Diagnostic (Stmt × List TokenTree) := do
  let stream ← (lex source).bind group
  Parser.initializedLetPrefix 16 stream.eofByte stream.trees

example : letPrefix "let x = &r#mut; tail" =
    .ok (.letBind ⟨0, 15⟩ ⟨⟨4, 5⟩, identAt ⟨4, 5⟩ "x", .immutable⟩ none
      (.borrow ⟨8, 14⟩ .immutable (pathAt ⟨9, 14⟩ "mut" true)),
      [wordAt 16 20 "tail"]) := by cbv

example : letPrefix "let x: T = &y;" =
    .ok (.letBind ⟨0, 14⟩ ⟨⟨4, 5⟩, identAt ⟨4, 5⟩ "x", .immutable⟩
      (some (.path ⟨7, 8⟩ (identAt ⟨7, 8⟩ "T") []))
      (.borrow ⟨11, 13⟩ .immutable (pathAt ⟨12, 13⟩ "y")), []) := by cbv

example : letPrefix "let mut x = ();" =
    .ok (.letBind ⟨0, 15⟩ ⟨⟨4, 9⟩, identAt ⟨8, 9⟩ "x", .mutable⟩ none
      (.unit ⟨12, 14⟩), []) := by cbv

private def wildcardStmt : Stmt :=
  .letPattern ⟨0, 11⟩ ⟨0, 3⟩ (.wildcard ⟨4, 5⟩) ⟨5, 6⟩
    (.borrow ⟨6, 10⟩ .immutable (.borrow ⟨7, 10⟩ .immutable (.unit ⟨8, 10⟩))) ⟨10, 11⟩

private def wildcardTokens : List TokenTree :=
  [wordAt 0 3 "let", wordAt 4 5 "_", punctAt 5 '=' .joint,
   punctAt 6 '&' .joint, punctAt 7 '&', .group .paren ⟨8, 9⟩ ⟨9, 10⟩ [], punctAt 10 ';']

example (suffix : List TokenTree) :
    Parser.initializedLetPrefix 5 16 (wildcardTokens ++ suffix) = .ok (wildcardStmt, suffix) := by
  apply checkedInitializedLetPrefix_complete (pat := .wildcard ⟨4, 5⟩) _ (by decide)
  refine .statement .wildcard (.omitted ?_) (.equals ?_)
    ⟨3, .shared (.shared .unit), by decide⟩ .wildcard
  · rintro ⟨_, _, colon⟩
    cases colon
  · intro fused
    cases fused

example : letPrefix "let _=&&(); tail" = .ok (wildcardStmt, [wordAt 12 16 "tail"]) := by cbv

example : letPrefix "let x = &raw;" =
    .ok (.letBind ⟨0, 13⟩ ⟨⟨4, 5⟩, identAt ⟨4, 5⟩ "x", .immutable⟩ none
      (.borrow ⟨8, 12⟩ .immutable (pathAt ⟨9, 12⟩ "raw")), []) := by cbv

example : Frontend.parseExpr "{let Pick(mut x,_) = &mut ();}" =
    .ok (.block (.mk ⟨0, 30⟩ [
      .letPattern ⟨1, 29⟩ ⟨1, 4⟩
        (.tupleStruct (identAt ⟨5, 9⟩ "Pick") ⟨9, 10⟩
          [.mutIdent ⟨10, 13⟩ (identAt ⟨14, 15⟩ "x"), .wildcard ⟨16, 17⟩]
          [⟨15, 16⟩] ⟨17, 18⟩)
        ⟨19, 20⟩ (.borrow ⟨21, 28⟩ .mutable (.unit ⟨26, 28⟩)) ⟨28, 29⟩] none)) := by cbv

-- Outside the independent scope, production continues to admit raw borrows
-- and calls. They cannot use the ordinary shared-borrow or bare-name rule.
example : ¬ ∃ expr rest depth, LetInitializerPrefix
    [punctAt 0 '&', wordAt 1 4 "raw", wordAt 5 8 "mut", wordAt 9 10 "x", punctAt 10 ';']
    expr rest depth := by
  rintro ⟨_, _, _, derives⟩
  unfold wordAt at derives
  generalize rawName : "raw" = spelling at derives
  cases derives with
  | shared inner => cases inner
  | mutable _ => simp at rawName

example : ¬ ∃ expr rest depth, LetInitializerPrefix
    [wordAt 0 1 "f", .group .paren ⟨1, 2⟩ ⟨2, 3⟩ [], punctAt 3 ';'] expr rest depth := by
  rintro ⟨_, _, _, derives⟩
  cases derives

private def issue (source : String) : Option (Phase × ErrorCode × Span) :=
  match Frontend.parseExpr source with
  | .error d => some (d.phase, d.code, d.span)
  | .ok _ => none

example : issue "{let x = &&mut ;}" = some (.parse, .expected, ⟨15, 16⟩) := by cbv
example : issue "{let x = &&mut raw}" = some (.parse, .expected, ⟨18, 18⟩) := by cbv

example : Frontend.parseExpr "{let x = &(); tail}" =
    .ok (.block (.mk ⟨0, 19⟩ [
      .letBind ⟨1, 13⟩ ⟨⟨5, 6⟩, identAt ⟨5, 6⟩ "x", .immutable⟩ none
        (.borrow ⟨9, 12⟩ .immutable (.unit ⟨10, 12⟩))]
      (some (pathAt ⟨14, 18⟩ "tail")))) := by cbv

#print axioms localLetInitPrefix_iff
#print axioms checkedInitializedLetPrefix_complete
#print axioms checkedInitializedLetPrefix_iff
#print axioms groupedInitializedLet_iff

end Silmaril.Languages.Rust.Grammar
