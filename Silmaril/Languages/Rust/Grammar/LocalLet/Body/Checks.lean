module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Languages.Rust.Grammar.LocalLet.Body.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Body

/-! # Ordered initialized-let body correspondence fixtures -/

namespace Silmaril.Languages.Rust.Grammar

set_option maxRecDepth 4096

private def wordAt (start stop : Nat) (spelling : String) : TokenTree :=
  .leaf ⟨start, stop⟩ (.word spelling)

private def punctAt (start : Nat) (ch : Char) (spacing := Spacing.alone) : TokenTree :=
  .leaf ⟨start, start + 1⟩ (.punct ch spacing)

private def lambdaAt (start stop : Nat) : Ident := ⟨⟨start, stop⟩, "λ", true⟩

private def pathAt (span : Span) (name : String) (raw := false) : Expr :=
  .path span ⟨span, name, raw⟩ []

private def firstTokens : List TokenTree :=
  [wordAt 1 4 "let", wordAt 5 8 "mut", wordAt 9 13 "r#λ", punctAt 13 ':',
   punctAt 15 '&', .group .paren ⟨16, 17⟩ ⟨17, 18⟩ [], punctAt 19 '=',
   punctAt 21 '&' .joint, punctAt 22 '&', wordAt 23 26 "mut", wordAt 27 30 "raw",
   punctAt 30 ';']

private def firstStmt : Stmt :=
  .letBind ⟨1, 31⟩ ⟨⟨5, 13⟩, lambdaAt 9 13, .mutable⟩
    (some (.ref ⟨15, 18⟩ none .immutable (.unit ⟨16, 18⟩)))
    (.borrow ⟨21, 30⟩ .immutable (.borrow ⟨22, 30⟩ .mutable (pathAt ⟨27, 30⟩ "raw")))

private def firstEntry : LetBodyEntry := ⟨.mutIdent ⟨5, 8⟩ (lambdaAt 9 13), firstStmt, 2, 3⟩

private theorem firstDerives (eof : Nat) (suffix : List TokenTree) :
    LetBodyDeclaration eof (firstTokens ++ suffix) firstEntry suffix := by
  refine .statement
    (.mutIdent (.raw (by decide) (by decide) (by decide) (by decide)) ?_)
    (.written (.colon ?_) ⟨rfl, 2, .sharedRef (.unit (.equals ?_)), by decide⟩)
    (.equals ?_) (.shared (.mutable (.named (.plain (by decide) (by decide) (by decide) (by decide)))))
    (.named (.mutIdent _ _))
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
  [wordAt 32 35 "let", wordAt 36 40 "Pick", .group .paren ⟨40, 41⟩ ⟨52, 53⟩
    [wordAt 41 42 "_", punctAt 42 ',', wordAt 44 47 "mut", wordAt 48 52 "r#λ"],
   punctAt 54 '=', wordAt 56 60 "pair", punctAt 60 ';']

private def secondPattern : Pattern :=
  .tupleStruct ⟨⟨36, 40⟩, "Pick", false⟩ ⟨40, 41⟩
    [.wildcard ⟨41, 42⟩, .mutIdent ⟨44, 47⟩ (lambdaAt 48 52)] [⟨42, 43⟩] ⟨52, 53⟩

private def secondStmt : Stmt :=
  .letPattern ⟨32, 61⟩ ⟨32, 35⟩ secondPattern ⟨54, 55⟩ (pathAt ⟨56, 60⟩ "pair") ⟨60, 61⟩

private def secondEntry : LetBodyEntry := ⟨secondPattern, secondStmt, 0, 1⟩

private theorem secondDerives (eof : Nat) (suffix : List TokenTree) :
    LetBodyDeclaration eof (secondTokens ++ suffix) secondEntry suffix := by
  refine .statement
    (.tupleStruct (.plain (by decide) (by decide) (by decide) (by decide))
      (.comma .wildcard (.last (.mutIdent (.raw (by decide) (by decide) (by decide) (by decide)) ?_))))
    (.omitted ?_) (.equals ?_) (.named (.plain (by decide) (by decide) (by decide) (by decide)))
    .tupleStruct
  · intro bad
    cases bad with
    | separator sep => cases sep
  · rintro ⟨_, _, colon⟩
    cases colon
  · intro fused
    cases fused

private def thirdTokens : List TokenTree :=
  [wordAt 62 65 "let", wordAt 66 70 "r#λ", punctAt 71 '=', punctAt 73 '&',
   wordAt 74 78 "r#λ", punctAt 78 ';']

private def thirdStmt : Stmt :=
  .letBind ⟨62, 79⟩ ⟨⟨66, 70⟩, lambdaAt 66 70, .immutable⟩ none
    (.borrow ⟨73, 78⟩ .immutable (pathAt ⟨74, 78⟩ "λ" true))

private def thirdEntry : LetBodyEntry := ⟨.ident (lambdaAt 66 70), thirdStmt, 0, 2⟩

private theorem thirdDerives (eof : Nat) (suffix : List TokenTree) :
    LetBodyDeclaration eof (thirdTokens ++ suffix) thirdEntry suffix := by
  refine .statement
    (.ident (.raw (by decide) (by decide) (by decide) (by decide)) ?_ ?_)
    (.omitted ?_) (.equals ?_) (.shared (.named (.raw (by decide) (by decide) (by decide) (by decide))))
    (.named (.ident _))
  · intro bad
    cases bad with
    | separator sep => cases sep
  · intro fields
    cases fields
  · rintro ⟨_, _, colon⟩
    cases colon
  · intro fused
    cases fused

private def entries : List LetBodyEntry := [firstEntry, secondEntry, thirdEntry]

private def children : List TokenTree := firstTokens ++ (secondTokens ++ thirdTokens)

private theorem bodyDerives (eof : Nat) : InitializedLetBody eof children entries :=
  .cons (firstDerives eof _) (.cons (secondDerives eof _) (.cons (thirdDerives eof []) .empty))

-- The second, tuple-struct declaration needs more fuel than the first.
-- The bound accounts for the body layer already consumed by the first statement.
example : initializedLetBodyFuel entries = 8 := by decide

private def groupTree : TokenTree := .group .brace ⟨0, 1⟩ ⟨79, 80⟩ children

private def expectedBlock : Block := .mk ⟨0, 80⟩ [firstStmt, secondStmt, thirdStmt] none
private def blockExpr : Expr := .block expectedBlock

example (suffix : List TokenTree) (outerEof : Nat) :
    Parser.parseBlock 9 ⟨groupTree :: suffix, outerEof⟩ =
      .ok (expectedBlock, ⟨suffix, outerEof⟩) :=
  Proofs.Languages.Rust.Grammar.blockExact (fuel := 8) (bodyDerives 79)
    (show initializedLetBodyFuel entries ≤ 8 by decide)

example : parseExprTrees 80 [groupTree] = .ok blockExpr :=
  (groupedInitializedLetBody_iff (bodyDerives 79) (by decide)).mpr rfl

example : parseExprTrees 80 [groupTree] ≠
    .ok (.block (.mk ⟨0, 80⟩ [secondStmt, firstStmt, thirdStmt] none)) := by
  intro parsed
  have equal := (groupedInitializedLetBody_iff (bodyDerives 79) (by decide)).mp parsed
  cases equal

private def source : String :=
  "{let mut r#λ: &() = &&mut raw; let Pick(_, mut r#λ) = pair; let r#λ = &r#λ;}"

example : (lex source).bind group = .ok ⟨.rust2024V1, 80, [groupTree]⟩ := by cbv
example : Frontend.parseExpr source = .ok blockExpr := by cbv

-- Identical written binder names are retained in source order with distinct spans.
private def xStmt (start stop nameStart valueStart : Nat) : Stmt :=
  .letBind ⟨start, stop⟩
    ⟨⟨nameStart, nameStart + 1⟩, ⟨⟨nameStart, nameStart + 1⟩, "x", false⟩, .immutable⟩
    none (.unit ⟨valueStart, valueStart + 2⟩)

example : Frontend.parseExpr "{let x=(); let x=();}" =
    .ok (.block (.mk ⟨0, 21⟩ [xStmt 1 10 5 7, xStmt 11 20 15 17] none)) := by cbv

-- Neither an empty statement nor a tail expression has a declaration rule.
example (eof : Nat) (suffix : List TokenTree) (statements : List LetBodyEntry) :
    ¬ InitializedLetBody eof (punctAt 20 ';' :: suffix) statements := by
  intro h
  cases h with
  | cons decl _ => cases decl

private def issue (text : String) : Option (Phase × ErrorCode × Span) :=
  match Frontend.parseExpr text with
  | .error d => some (d.phase, d.code, d.span)
  | .ok _ => none

-- The final missing semicolon points at the closing brace's start (20),
-- while a sibling after a complete brace group points at that sibling.
example : issue "{let x=(); let _=&()}" = some (.parse, .expected, ⟨20, 20⟩) := by cbv
example : issue "{let x=(); let _=&;}" = some (.parse, .expected, ⟨18, 19⟩) := by cbv
example : issue "{let x=(); let _=&();};" = some (.parse, .trailingInput, ⟨22, 23⟩) := by cbv

private def secondWildcard : Stmt :=
  .letPattern ⟨11, 21⟩ ⟨11, 14⟩ (.wildcard ⟨15, 16⟩) ⟨16, 17⟩
    (.borrow ⟨17, 20⟩ .immutable (.unit ⟨18, 20⟩)) ⟨20, 21⟩

example : Frontend.parseExpr "{let x=(); let _=&(); x}" =
    .ok (.block (.mk ⟨0, 24⟩ [xStmt 1 10 5 7, secondWildcard] (some (pathAt ⟨22, 23⟩ "x")))) := by cbv

example : Frontend.parseExpr "{let x=(); let _=&();;}" =
    .ok (.block (.mk ⟨0, 23⟩ [xStmt 1 10 5 7, secondWildcard, .empty ⟨21, 22⟩] none)) := by cbv

#print axioms initializedLetBody_statements_unique
#print axioms groupedInitializedLetBody_iff

end Silmaril.Languages.Rust.Grammar
