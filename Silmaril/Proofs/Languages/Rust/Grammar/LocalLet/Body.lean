module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Body.Defs
import Silmaril.Languages.Rust.Grammar.LocalLet.Type.Thms
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Proofs.Languages.Rust.Grammar.Pattern
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Initializer

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser

private theorem parseInitializerCursor {input rest : List TokenTree} {expr : Expr}
    {depth fuel eof : Nat} (derives : LetInitializerPrefix input expr rest depth)
    (enough : depth + 2 ≤ fuel) :
    Parser.parseExpr fuel .expr ⟨input, eof⟩ =
      .ok (⟨expr, .operand (nonAssignment derives)⟩, ⟨rest, eof⟩) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    have operand : parsePrefix fuel .expr ⟨input, eof⟩ =
        .ok (⟨expr, nonAssignment derives⟩, ⟨rest, eof⟩) :=
      (parseInitializerOperand_iff derives fuel eof).mpr
        ⟨Nat.le_of_succ_le_succ enough, rfl⟩
    obtain ⟨semi, spacing, suffix, rfl⟩ := stmtBoundary derives
    have expressionContext : (ExprContext.expr == ExprContext.statement) = false := rfl
    rw [Parser.parseExpr]
    simp [expressionContext, operand, noEqualsAtSemi, bind, Except.bind, pure, Except.pure]

private theorem declarationStep {fuel eof : Nat} {trees rest : List TokenTree} {entry : LetBodyEntry}
    (derives : LetBodyDeclaration eof trees entry rest) (enough : entry.requiredFuel ≤ fuel) :
    ∃ span input, trees = .leaf span (.word "let") :: input ∧
      initializedLet (Parser.parseExpr fuel .expr) fuel span ⟨input, eof⟩ =
        .ok (entry.statement, ⟨rest, eof⟩) := by
  have ⟨patternFuel, typeFuel, initializerFuel⟩ :
      patternWeight entry.pattern ≤ fuel ∧ entry.typeDepthBound ≤ fuel ∧
        entry.initializerDepth + 2 ≤ fuel := by
    simpa only [LetBodyEntry.requiredFuel, Nat.max_le] using enough
  cases derives with
  | @statement patternInput afterPattern afterAnnotation initInput rest letSpan eqSpan semiSpan
      spacing pat annotation init stmt initEof pattern annotationRule equalToken initializer ast =>
    refine ⟨letSpan, patternInput, rfl, ?_⟩
    obtain ⟨admissible, buildAST⟩ := ast_complete ast
    have annotated : LetAnnotation (TypeStep fuel eof) eof afterPattern annotation
        afterAnnotation initEof := by
      cases annotationRule with
      | omitted noColon => exact .omitted noColon
      | written colon spec =>
        obtain ⟨rfl, depth, typeRule, bound⟩ := spec
        exact .written colon
          ((Silmaril.Languages.Rust.Grammar.localLetTypePrefix_iff typeRule).mpr
            ⟨Nat.le_trans bound typeFuel, rfl, rfl, rfl⟩)
    have patParsed := parsePattern_complete (eof := eof) pattern patternFuel
    have annotationParsed := annotation_complete annotated admissible
    have equalParsed := equals_complete initEof equalToken
    have initializerParsed := parseInitializerCursor (eof := initEof) initializer initializerFuel
    have sameEof : initEof = eof := by
      cases annotationRule with
      | omitted => rfl
      | written _ spec => exact spec.1
    subst initEof
    simp [initializedLet, patParsed, annotationParsed, equalParsed, initializerParsed,
      require, requirePunct, punct, bind, Except.bind, pure, Except.pure]
    exact buildAST

private theorem bodyContentsExact {trees : List TokenTree} {entries : List LetBodyEntry} {eof : Nat}
    (derives : InitializedLetBody eof trees entries) {fuel : Nat}
    (enough : initializedLetBodyFuel entries ≤ fuel) :
    parseBlockContents fuel ⟨trees, eof⟩ = .ok (entries.map (·.statement), none) := by
  induction derives generalizing fuel with
  | empty =>
    cases fuel with
    | zero => simp [initializedLetBodyFuel] at enough
    | succ fuel => simp [parseBlockContents, pure, Except.pure]
  | @cons trees rest entry entries decl tail ih =>
    cases fuel with
    | zero => simp [initializedLetBodyFuel] at enough
    | succ fuel =>
      have bounds : entry.requiredFuel ≤ fuel ∧ initializedLetBodyFuel entries ≤ fuel := by
        simpa only [initializedLetBodyFuel, Nat.add_one_le_add_one_iff, Nat.max_le] using enough
      obtain ⟨span, input, rfl, step⟩ := declarationStep decl bounds.1
      have next := ih bounds.2
      rw [parseBlockContents]
      simp [punct, word, step, next, bind, Except.bind, pure, Except.pure]

public theorem initializedLetBody_statements_unique {trees : List TokenTree} {eof : Nat}
    {left right : List LetBodyEntry} (h : InitializedLetBody eof trees left)
    (k : InitializedLetBody eof trees right) :
    left.map (·.statement) = right.map (·.statement) := by
  let fuel := max (initializedLetBodyFuel left) (initializedLetBodyFuel right)
  have first := bodyContentsExact h (fuel := fuel) (Nat.le_max_left ..)
  have second := bodyContentsExact k (fuel := fuel) (Nat.le_max_right ..)
  exact congrArg Prod.fst (Except.ok.inj (first.symm.trans second))

private theorem blockExact {fuel outerEof : Nat} {openSpan closeSpan : Span}
    {children suffix : List TokenTree} {entries : List LetBodyEntry}
    (derives : InitializedLetBody closeSpan.startByte children entries)
    (enough : initializedLetBodyFuel entries ≤ fuel) :
    parseBlock (fuel + 1) ⟨.group .brace openSpan closeSpan children :: suffix, outerEof⟩ =
      .ok (.mk ⟨openSpan.startByte, closeSpan.endByte⟩ (entries.map (·.statement)) none,
        ⟨suffix, outerEof⟩) := by
  have body := bodyContentsExact derives enough
  rw [parseBlock]
  simp [bracedBlock, groupTokens, require, body, bind, Except.bind, pure, Except.pure]

private theorem bracedLetBodyExpr {fuel eof : Nat} {openSpan closeSpan : Span}
    {children : List TokenTree} {entries : List LetBodyEntry}
    (derives : InitializedLetBody closeSpan.startByte children entries)
    (enough : initializedLetBodyFuel entries ≤ fuel) :
    Parser.parseExpr (fuel + 4) .expr ⟨[.group .brace openSpan closeSpan children], eof⟩ =
      .ok (⟨.block (.mk ⟨openSpan.startByte, closeSpan.endByte⟩ (entries.map (·.statement)) none),
        .operand trivial⟩, ⟨[], eof⟩) := by
  let trees : List TokenTree := [.group .brace openSpan closeSpan children]
  let block : Block := .mk ⟨openSpan.startByte, closeSpan.endByte⟩ (entries.map (·.statement)) none
  have braced : parseBlock (fuel + 1) ⟨trees, eof⟩ = .ok (block, ⟨[], eof⟩) :=
    blockExact derives enough
  have atom : parseAtom (fuel + 2) .expr ⟨trees, eof⟩ =
      .ok (⟨.block block, trivial⟩, ⟨[], eof⟩) := by
    rw [parseAtom]
    simp [trees, loopLabel, optionalLabel, word, punct, group, groupTokens, braced,
      bind, Except.bind, pure, Except.pure]
  have pre : parsePrefix (fuel + 3) .expr ⟨trees, eof⟩ =
      .ok (⟨.block block, trivial⟩, ⟨[], eof⟩) := by
    rw [parsePrefix]
    simp [trees, punct, atom, isLoopExpr, bind, Except.bind]
    rw [parsePostfix]
    rfl
  change Parser.parseExpr (fuel + 4) .expr ⟨trees, eof⟩ =
    .ok (⟨.block block, .operand trivial⟩, ⟨[], eof⟩)
  rw [Parser.parseExpr]
  have expressionContext : (ExprContext.expr == ExprContext.statement) = false := rfl
  simp [expressionContext, pre, equals, jointPair, punct, bind, Except.bind, pure, Except.pure]

public theorem groupedInitializedLetBody_iff {eof : Nat} {openSpan closeSpan : Span}
    {children : List TokenTree} {entries : List LetBodyEntry} {expr : Expr}
    (derives : InitializedLetBody closeSpan.startByte children entries)
    (enough : initializedLetBodyFuel entries ≤ 8 * eof + 12) :
    parseExprTrees eof [.group .brace openSpan closeSpan children] = .ok expr ↔
      expr = .block (.mk ⟨openSpan.startByte, closeSpan.endByte⟩ (entries.map (·.statement)) none) := by
  have run := bracedLetBodyExpr (eof := eof) (openSpan := openSpan) derives enough
  simp [parseExprTrees, expression, budget, run, finish, bind, Except.bind,
    pure, Except.pure, Except.map, eq_comm]

end Silmaril.Proofs.Languages.Rust.Grammar
