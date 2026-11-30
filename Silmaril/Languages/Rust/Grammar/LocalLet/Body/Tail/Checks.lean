module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Languages.Rust.Grammar.LocalLet.Body.Tail.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Body.Tail

/-! # Scoped final expression and semicolon fixtures -/

namespace Silmaril.Languages.Rust.Grammar

set_option maxRecDepth 4096

private def wordAt (start stop : Nat) (spelling : String) : TokenTree :=
  .leaf ⟨start, stop⟩ (.word spelling)

private def punctAt (start : Nat) (ch : Char) (spacing := Spacing.alone) : TokenTree :=
  .leaf ⟨start, start + 1⟩ (.punct ch spacing)

private def lambdaAt (start stop : Nat) : Ident := ⟨⟨start, stop⟩, "λ", true⟩
private def lambdaPath (start stop : Nat) : Expr := .path ⟨start, stop⟩ (lambdaAt start stop) []

private def firstTokens : List TokenTree :=
  [wordAt 1 4 "let", wordAt 5 8 "mut", wordAt 9 13 "r#λ", punctAt 13 ':',
   .group .paren ⟨15, 16⟩ ⟨16, 17⟩ [], punctAt 17 '=',
   .group .paren ⟨18, 19⟩ ⟨19, 20⟩ [], punctAt 20 ';']

private def firstStmt : Stmt :=
  .letBind ⟨1, 21⟩ ⟨⟨5, 13⟩, lambdaAt 9 13, .mutable⟩ (some (.unit ⟨15, 17⟩)) (.unit ⟨18, 20⟩)

private def firstEntry : LetBodyEntry := ⟨.mutIdent ⟨5, 8⟩ (lambdaAt 9 13), firstStmt, 1, 1⟩

private theorem firstDerives (eof : Nat) (suffix : List TokenTree) :
    LetBodyDeclaration eof (firstTokens ++ suffix) firstEntry suffix := by
  refine .statement
    (.mutIdent (.raw (by decide) (by decide) (by decide) (by decide)) ?_)
    (.written (.colon ?_) ⟨rfl, 1, .unit (.equals ?_), by decide⟩)
    (.equals ?_) .unit (.named (.mutIdent _ _))
  · intro bad
    cases bad with
    | separator sep => cases sep
  · rintro ⟨_, _, sep⟩
    cases sep
  · intro fused
    cases fused
  · intro fused
    cases fused

private def secondTokens : List TokenTree :=
  [wordAt 22 25 "let", wordAt 26 27 "_", punctAt 27 '=' .joint, punctAt 28 '&',
   wordAt 29 33 "r#λ", punctAt 33 ';']

private def secondStmt : Stmt :=
  .letPattern ⟨22, 34⟩ ⟨22, 25⟩ (.wildcard ⟨26, 27⟩) ⟨27, 28⟩
    (.borrow ⟨28, 33⟩ .immutable (lambdaPath 29 33)) ⟨33, 34⟩

private def secondEntry : LetBodyEntry := ⟨.wildcard ⟨26, 27⟩, secondStmt, 0, 2⟩
private def entries : List LetBodyEntry := [firstEntry, secondEntry]
private def statements : List Stmt := [firstStmt, secondStmt]

private theorem secondDerives (eof : Nat) (suffix : List TokenTree) :
    LetBodyDeclaration eof (secondTokens ++ suffix) secondEntry suffix := by
  refine .statement .wildcard (.omitted ?_) (.equals ?_)
    (.shared (.named (.raw (by decide) (by decide) (by decide) (by decide)))) .wildcard
  · rintro ⟨_, _, colon⟩
    cases colon
  · intro fused
    cases fused

private def endTokens : List TokenTree :=
  [punctAt 35 '&' .joint, punctAt 36 '&', wordAt 37 40 "mut", wordAt 41 45 "r#λ"]

private def value : Expr :=
  .borrow ⟨35, 45⟩ .immutable (.borrow ⟨36, 45⟩ .mutable (lambdaPath 41 45))

private theorem valueDerives : LetBodyTailExpr endTokens value 3 :=
  .shared (.mutable (.named (.raw (by decide) (by decide) (by decide) (by decide))))

private theorem bodyDerives (eof : Nat) {tokens : List TokenTree} {ending : LetBodyEnding}
    (last : LetBodyEnd tokens ending) :
    InitializedLetBodyWithTail eof (firstTokens ++ (secondTokens ++ tokens)) entries ending :=
  .cons (firstDerives eof _) (.cons (secondDerives eof _) (.finish last))

private def braced (close : Nat) (ending : List TokenTree) : TokenTree :=
  .group .brace ⟨0, 1⟩ ⟨close, close + 1⟩ (firstTokens ++ (secondTokens ++ ending))

private def absentBlock : Block := .mk ⟨0, 35⟩ statements none
private def tailBlock : Block := .mk ⟨0, 46⟩ statements (some value)
private def semiBlock : Block := .mk ⟨0, 47⟩ (statements ++ [.exprSemi ⟨35, 46⟩ value]) none

example : parseExprTrees 35 [braced 34 []] = .ok (.block absentBlock) :=
  (groupedInitializedLetBodyWithTail_iff (bodyDerives 34 .empty) (by decide)).mpr rfl

example : parseExprTrees 46 [braced 45 endTokens] = .ok (.block tailBlock) :=
  (groupedInitializedLetBodyWithTail_iff (bodyDerives 45 (.tail valueDerives)) (by decide)).mpr rfl

example : parseExprTrees 47 [braced 46 (endTokens ++ [punctAt 45 ';'])] = .ok (.block semiBlock) :=
  (groupedInitializedLetBodyWithTail_iff
    (bodyDerives 46 (.terminated (span := ⟨45, 46⟩) (spacing := .alone) valueDerives)) (by decide)).mpr rfl

example (suffix : List TokenTree) (outerEof : Nat) :
    Parser.parseBlock 9 ⟨braced 45 endTokens :: suffix, outerEof⟩ =
      .ok (tailBlock, ⟨suffix, outerEof⟩) :=
  Proofs.Languages.Rust.Grammar.blockWithTailExact (fuel := 8)
    (bodyDerives 45 (.tail valueDerives))
    (show initializedLetBodyWithTailFuel entries (.tail value 3) ≤ 8 by decide)

example : Parser.parseBlock 8 ⟨[braced 45 endTokens], 46⟩ =
    .error ⟨.parse, .unsupported, ⟨41, 45⟩, none, "parser recursion budget exhausted"⟩ := by cbv

example : Frontend.parseExpr "{let mut r#λ: ()=(); let _=&r#λ;}" = .ok (.block absentBlock) := by cbv
example : Frontend.parseExpr "{let mut r#λ: ()=(); let _=&r#λ; &&mut r#λ}" =
    .ok (.block tailBlock) := by cbv
example : Frontend.parseExpr "{let mut r#λ: ()=(); let _=&r#λ; &&mut r#λ;}" =
    .ok (.block semiBlock) := by cbv

example : Frontend.parseExpr "{let _=(); ()}" =
    .ok (.block (.mk ⟨0, 14⟩ [
      .letPattern ⟨1, 10⟩ ⟨1, 4⟩ (.wildcard ⟨5, 6⟩) ⟨6, 7⟩ (.unit ⟨7, 9⟩) ⟨9, 10⟩]
      (some (.unit ⟨11, 13⟩)))) := by cbv

private def issue (text : String) : Option (Phase × ErrorCode × Span) :=
  match Frontend.parseExpr text with
  | .error d => some (d.phase, d.code, d.span)
  | .ok _ => none

example : issue "{let x=(); let _=&x; &&mut }" = some (.parse, .expected, ⟨27, 27⟩) := by cbv
example : issue "{let x=(); let _=&x; &&mut ;}" = some (.parse, .expected, ⟨27, 28⟩) := by cbv
example : issue "{let x=(); let _=&x; x x}" = some (.parse, .expected, ⟨23, 24⟩) := by cbv
example : issue "{let x=(); let _=&x; x};" = some (.parse, .trailingInput, ⟨23, 24⟩) := by cbv
example : issue "{let x=(); let _=&x}" = some (.parse, .expected, ⟨19, 19⟩) := by cbv

#print axioms groupedInitializedLetBodyWithTail_iff

end Silmaril.Languages.Rust.Grammar
