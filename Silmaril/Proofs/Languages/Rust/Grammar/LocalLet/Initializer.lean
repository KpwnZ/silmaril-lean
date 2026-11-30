module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Initializer.Defs
import Silmaril.Languages.Rust.Grammar.LocalLet.Type.Thms
import Silmaril.Languages.Rust.Grammar.Pattern.Thms
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Proofs.Languages.Rust.Grammar.FnTypeParams
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Type

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser

private theorem identNeKeyword {span : Span} {spelling keyword : String} {name : Ident}
    (ident : FnTypeParamIdent span spelling name)
    (reserved : isRust2024Reserved keyword = true) (plain : rawIdentText keyword = none) :
    spelling ≠ keyword := by
  rintro rfl
  cases ident <;> simp_all

private abbrev semiToken (span : Span) (spacing : Spacing) : TokenTree :=
  .leaf span (.punct ';' spacing)

private theorem noColonAtSemi (span : Span) (spacing : Spacing) (suffix : List TokenTree)
    (eof : Nat) : colonColon ⟨semiToken span spacing :: suffix, eof⟩ = none := by
  cases suffix <;> simp [colonColon, splitSimplePathSeparator, pathSeparatorSpan]

private theorem namedAtom {span semi : Span} {spelling : String} {name : Ident}
    {spacing : Spacing} {suffix : List TokenTree} (ident : FnTypeParamIdent span spelling name)
    (fuel eof : Nat) :
    parseAtom (fuel + 1) .expr
      ⟨.leaf span (.word spelling) :: semiToken semi spacing :: suffix, eof⟩ =
      .ok (⟨.path span name [], trivial⟩, ⟨semiToken semi spacing :: suffix, eof⟩) := by
  have bare := identifier_complete ident eof (semiToken semi spacing :: suffix)
  have nameSpan : name.span = span := by cases ident <;> rfl
  have segment : Parser.pathSegment (parseTy fuel) fuel .expr
        ⟨.leaf span (.word spelling) :: semiToken semi spacing :: suffix, eof⟩ =
      .ok (⟨.ident name, none⟩, ⟨semiToken semi spacing :: suffix, eof⟩) := by
    simp [Parser.pathSegment, pathName, identNotKeyword ident, punct, bare,
      noColonAtSemi, bind, Except.bind, pure, Except.pure, Except.map]
  have notLoop := identNeKeyword ident (keyword := "loop") rfl rfl
  have notWhile := identNeKeyword ident (keyword := "while") rfl rfl
  have notFor := identNeKeyword ident (keyword := "for") rfl rfl
  have notBreak := identNeKeyword ident (keyword := "break") rfl rfl
  have notContinue := identNeKeyword ident (keyword := "continue") rfl rfl
  rw [parseAtom]
  simp [loopLabel, optionalLabel, punct, word, notLoop, notWhile,
    notFor, notBreak, notContinue, group, groupTokens,
    bind, Except.bind, pure, Except.pure]
  unfold parsePath
  simp only [colonColon, splitSimplePathSeparator, pathSeparatorSpan, Option.map_none]
  simp only [punct, Bool.and_false, Bool.false_eq_true, ite_false, segment, bind, Except.bind]
  rw [pathSteps]
  simp [noColonAtSemi, pathAs, identSegment, segmentEnd, PathName.span, nameSpan,
    pure, Except.pure]
  rfl

private theorem unitAtom (openSpan closeSpan semi : Span) (spacing : Spacing)
    (suffix : List TokenTree) (fuel eof : Nat) :
    parseAtom (fuel + 1) .expr
      ⟨.group .paren openSpan closeSpan [] :: semiToken semi spacing :: suffix, eof⟩ =
      .ok (⟨.unit ⟨openSpan.startByte, closeSpan.endByte⟩, trivial⟩,
        ⟨semiToken semi spacing :: suffix, eof⟩) := by
  rw [parseAtom]
  simp [loopLabel, optionalLabel, punct, word, group, groupTokens, bind, Except.bind,
    pure, Except.pure]

private theorem noBorrowModifiers {input rest : List TokenTree} {operand : Expr} {depth : Nat}
    (h : LetInitializerPrefix input operand rest depth) (eof : Nat) :
    rawBorrowModifiers ⟨input, eof⟩ = none ∧
      mutability ⟨input, eof⟩ = (.immutable, ⟨input, eof⟩) := by
  cases h with
  | @named _ _ spelling _ _ _ ident =>
    have notMut := identNeKeyword ident (keyword := "mut") rfl rfl
    simp [rawBorrowModifiers, mutability, word, notMut]
  | unit | shared | mutable => simp [rawBorrowModifiers, mutability, word]

private theorem borrowStep {input : List TokenTree} {amp : Span} {spacing : Spacing}
    {eof fuel : Nat} {mode : Mutability} {after : Cursor}
    (ordinary : rawBorrowModifiers ⟨input, eof⟩ = none)
    (qualifier : mutability ⟨input, eof⟩ = (mode, after)) :
    parsePrefix (fuel + 1) .expr ⟨.leaf amp (.punct '&' spacing) :: input, eof⟩ =
      (parsePrefix fuel .expr after).map (fun (operand, rest) =>
        (⟨.borrow ⟨amp.startByte, operand.val.span.endByte⟩ mode operand.val, trivial⟩, rest)) := by
  have opening : punct '&' ⟨.leaf amp (.punct '&' spacing) :: input, eof⟩ =
      some (amp, ⟨input, eof⟩) := by simp [punct]
  rw [parsePrefix, opening]
  simp [ordinary, qualifier, ExprContext.operand, bind, Except.bind, pure, Except.pure, Except.map]

private theorem stmtBoundary {input rest : List TokenTree} {expr : Expr} {depth : Nat}
    (h : LetInitializerPrefix input expr rest depth) :
    ∃ semi spacing suffix, rest = semiToken semi spacing :: suffix := by
  induction h with
  | unit | named => exact ⟨_, _, _, rfl⟩
  | shared _ ih | mutable _ ih => exact ih

private theorem nonAssignment {input rest : List TokenTree} {expr : Expr} {depth : Nat}
    (h : LetInitializerPrefix input expr rest depth) : IsNonAssignment expr := by
  cases h <;> trivial

private theorem noSuffixAtSemi (receiver : Operand) (fuel eof : Nat)
    (semi : Span) (spacing : Spacing) (suffix : List TokenTree) :
    parsePostfix (fuel + 1) receiver ⟨semiToken semi spacing :: suffix, eof⟩ =
      .ok (receiver, ⟨semiToken semi spacing :: suffix, eof⟩) := by
  rw [parsePostfix]
  simp [group, groupTokens, methodDot, jointPair, punct, pure, Except.pure]

private theorem parsePrefixTerminal {token : TokenTree} {suffix : List TokenTree} {semi : Span}
    {spacing : Spacing} {atom : Operand} {fuel eof : Nat}
    (noAmp : punct '&' ⟨token :: semiToken semi spacing :: suffix, eof⟩ = none)
    (noStar : punct '*' ⟨token :: semiToken semi spacing :: suffix, eof⟩ = none)
    (base : parseAtom (fuel + 1) .expr ⟨token :: semiToken semi spacing :: suffix, eof⟩ =
      .ok (atom, ⟨semiToken semi spacing :: suffix, eof⟩)) :
    parsePrefix (fuel + 2) .expr ⟨token :: semiToken semi spacing :: suffix, eof⟩ =
      .ok (atom, ⟨semiToken semi spacing :: suffix, eof⟩) := by
  rw [parsePrefix, noAmp, noStar]
  have expressionContext : (ExprContext.expr == ExprContext.statement) = false := rfl
  simp [base, noSuffixAtSemi, expressionContext, bind, Except.bind]

private theorem terminal_iff {token : TokenTree} {suffix : List TokenTree} {semi : Span}
    {spacing : Spacing} {atom : Operand} {value : Parsed Operand} (fuel eof : Nat)
    (noAmp : punct '&' ⟨token :: semiToken semi spacing :: suffix, eof⟩ = none)
    (noStar : punct '*' ⟨token :: semiToken semi spacing :: suffix, eof⟩ = none)
    (base : ∀ n, parseAtom (n + 1) .expr ⟨token :: semiToken semi spacing :: suffix, eof⟩ =
      .ok (atom, ⟨semiToken semi spacing :: suffix, eof⟩)) :
    parsePrefix fuel .expr ⟨token :: semiToken semi spacing :: suffix, eof⟩ = .ok value ↔
      2 ≤ fuel ∧ value = (atom, ⟨semiToken semi spacing :: suffix, eof⟩) := by
  cases fuel with
  | zero => simp [parsePrefix]
  | succ fuel =>
    cases fuel with
    | zero =>
      rw [parsePrefix, noAmp, noStar]
      simp [parseAtom, bind, Except.bind]
    | succ fuel => simp [parsePrefixTerminal noAmp noStar (base fuel), eq_comm]

private theorem parseInitializerOperand_iff {input rest : List TokenTree} {expr : Expr}
    {depth : Nat} (h : LetInitializerPrefix input expr rest depth) (fuel eof : Nat)
    {value : Parsed Operand} :
    parsePrefix fuel .expr ⟨input, eof⟩ = .ok value ↔
      depth + 1 ≤ fuel ∧ value = (⟨expr, nonAssignment h⟩, ⟨rest, eof⟩) := by
  induction h generalizing fuel value with
  | unit => exact terminal_iff fuel eof rfl rfl (fun n => unitAtom _ _ _ _ _ n eof)
  | named ident => exact terminal_iff fuel eof rfl rfl (fun n => namedAtom ident n eof)
  | shared inner ih =>
    cases fuel with
    | zero => simp [parsePrefix]
    | succ fuel =>
      obtain ⟨ordinary, qualifier⟩ := noBorrowModifiers inner eof
      rw [borrowStep ordinary qualifier, mapOk_iff (fun _ => ih fuel)]
      simp
  | mutable inner ih =>
    cases fuel with
    | zero => simp [parsePrefix]
    | succ fuel =>
      rw [borrowStep (by rfl) (by rfl), mapOk_iff (fun _ => ih fuel)]
      simp

private theorem noEqualsAtSemi (span : Span) (spacing : Spacing) (suffix : List TokenTree)
    (eof : Nat) : equals ⟨semiToken span spacing :: suffix, eof⟩ = none := by
  cases suffix <;> simp [equals, jointPair, punct]

public theorem localLetInitPrefix_iff {input rest rest' : List TokenTree} {expr expr' : Expr}
    {fuel eof depth : Nat} (h : LetInitializerPrefix input expr rest depth) :
    localLetInitPrefix fuel eof input = .ok (expr', rest') ↔
      depth + 2 ≤ fuel ∧ expr' = expr ∧ rest' = rest := by
  unfold localLetInitPrefix
  cases fuel with
  | zero => simp [Parser.parseExpr, bind, Except.bind]
  | succ fuel =>
    rw [Parser.parseExpr]
    have expressionContext : (ExprContext.expr == ExprContext.statement) = false := rfl
    simp only [expressionContext, Bool.false_and, Bool.false_eq_true, ite_false,
      bind, Except.bind]
    obtain ⟨semi, spacing, suffix, rfl⟩ := stmtBoundary h
    cases parsed : parsePrefix fuel .expr ⟨input, eof⟩ with
    | error =>
      refine ⟨by simp, ?_⟩
      rintro ⟨enough, rfl, rfl⟩
      rw [(parseInitializerOperand_iff h fuel eof).mpr ⟨Nat.le_of_succ_le_succ enough, rfl⟩] at parsed
      cases parsed
    | ok result =>
      obtain ⟨enough, rfl⟩ := (parseInitializerOperand_iff h fuel eof).mp parsed
      simp [noEqualsAtSemi, pure, Except.pure, enough, eq_comm]

private theorem typeStep {fuel eof endByte : Nat} {input rest : List TokenTree} {ty : Ty}
    (h : ScopedLetType eof (· ≤ fuel) input ty rest endByte) :
    localLetTypePrefix fuel eof input = .ok (ty, rest, endByte) := by
  obtain ⟨rfl, depth, derives, enough⟩ := h
  exact (Silmaril.Languages.Rust.Grammar.localLetTypePrefix_iff derives).mpr
    ⟨enough, rfl, rfl, rfl⟩

private theorem afterAnnotation_eq {fuel eof e₁ e₂ : Nat} {input left right : List TokenTree}
    {a b : Option Ty}
    (h : LetAnnotation (ScopedLetType eof (· ≤ fuel)) eof input a left e₁)
    (k : LetAnnotation (ScopedLetType eof (· ≤ fuel)) eof input b right e₂) :
    left = right ∧ e₁ = e₂ := by
  cases h with
  | omitted noColon =>
    cases k with
    | omitted => exact ⟨rfl, rfl⟩
    | written start _ => exact (noColon ⟨_, _, start⟩).elim
  | written start typeDerives =>
    cases k with
    | omitted noColon => exact (noColon ⟨_, _, start⟩).elim
    | written otherStart otherType =>
      have sameColon := Option.some.inj ((colon_complete eof start).symm.trans
        (colon_complete eof otherStart))
      have sameInput := congrArg (fun x : Span × Cursor => x.2.trees) sameColon
      dsimp at sameInput
      subst_vars
      have sameType := Except.ok.inj ((typeStep typeDerives).symm.trans (typeStep otherType))
      exact Prod.mk.inj (congrArg Prod.snd sameType)

private theorem afterEquals_eq {input left right : List TokenTree} {a b : Span}
    (h : LetEquals input a left) (k : LetEquals input b right) : left = right := by
  cases h
  cases k
  rfl

private theorem checkedInitializedLetPrefix_sound {fuel eof : Nat} {trees rest shapeRest : List TokenTree}
    {shapePat : Pattern} {stmt shapeStmt : Stmt}
    (scope : BorrowInitializedLet fuel eof (fun _ => True) trees shapePat shapeStmt shapeRest)
    (parsed : initializedLetPrefix fuel eof trees = .ok (stmt, rest)) :
    CheckedInitializedLet fuel eof trees shapePat stmt rest := by
  have head : ScopedLocalLetHead eof trees := by
    cases scope with
    | statement pattern annotation _ _ _ =>
      cases annotation with
      | omitted noColon => exact .head pattern (.omitted noColon)
      | written start spec =>
        obtain ⟨offset, depth, derives, _⟩ := spec
        exact .head pattern (.written start ⟨offset, depth, derives, trivial⟩)
  obtain ⟨pat, result⟩ :=
    Silmaril.Languages.Rust.Grammar.scopedInitializedLetPrefix_sound head parsed
  cases result with
  | statement pattern annotation equalsToken init ast =>
    cases scope with
    | statement shapePattern shapeAnnotation shapeEquals shapeInit _ =>
      let common := max (patternWeight pat) (patternWeight shapePat)
      have first := Silmaril.Languages.Rust.Grammar.patternPrefixWithFuel_complete
        (fuel := common) (eofByte := eof) pattern (Nat.le_max_left ..)
      have second := Silmaril.Languages.Rust.Grammar.patternPrefixWithFuel_complete
        (fuel := common) (eofByte := eof) shapePattern (Nat.le_max_right ..)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (first.symm.trans second))
      obtain ⟨rfl, rfl⟩ := afterAnnotation_eq shapeAnnotation annotation
      have sameInit := afterEquals_eq shapeEquals equalsToken
      rw [sameInit] at shapeInit
      obtain ⟨depth, derives, _⟩ := shapeInit
      obtain ⟨bound, rfl, sameRest⟩ := (localLetInitPrefix_iff derives).mp init
      exact .statement pattern annotation equalsToken
        ⟨depth, sameRest.symm ▸ derives, bound⟩ ast

public theorem checkedInitializedLetPrefix_complete {fuel eof : Nat} {trees rest : List TokenTree}
    {pat : Pattern} {stmt : Stmt} (h : CheckedInitializedLet fuel eof trees pat stmt rest)
    (enough : patternWeight pat ≤ fuel) : initializedLetPrefix fuel eof trees = .ok (stmt, rest) := by
  apply Silmaril.Languages.Rust.Grammar.scopedInitializedLetPrefix_complete _ enough
  cases h with
  | statement pattern annotation equalsToken initializer ast =>
    obtain ⟨depth, derives, bound⟩ := initializer
    exact .statement pattern annotation equalsToken
      ((localLetInitPrefix_iff derives).mpr ⟨bound, rfl, rfl⟩) ast

public theorem checkedInitializedLetPrefix_iff {fuel eof : Nat} {trees rest shapeRest : List TokenTree}
    {shapePat : Pattern} {stmt shapeStmt : Stmt}
    (scope : BorrowInitializedLet fuel eof (fun _ => True) trees shapePat shapeStmt shapeRest)
    (enough : patternWeight shapePat ≤ fuel) :
    initializedLetPrefix fuel eof trees = .ok (stmt, rest) ↔
      CheckedInitializedLet fuel eof trees shapePat stmt rest :=
  ⟨checkedInitializedLetPrefix_sound scope, fun derives =>
    checkedInitializedLetPrefix_complete derives enough⟩

private theorem initializedLetEndsGroup {fuel eof : Nat} {letSpan : Span} {body : List TokenTree}
    {stmt : Stmt}
    (parsed : initializedLetPrefix (fuel + 1) eof (.leaf letSpan (.word "let") :: body) =
      .ok (stmt, [])) :
    parseBlockContents (fuel + 2) ⟨.leaf letSpan (.word "let") :: body, eof⟩ =
      .ok ([stmt], none) := by
  unfold initializedLetPrefix at parsed
  simp only [word, BEq.refl, ite_true, require, bind, Except.bind] at parsed
  cases found : initializedLet (Parser.parseExpr (fuel + 1) .expr) (fuel + 1) letSpan
      ⟨body, eof⟩ with
  | error => simp [found] at parsed
  | ok value =>
    obtain ⟨statement, ⟨remaining, endByte⟩⟩ := value
    simp [found, pure, Except.pure] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    rw [parseBlockContents]
    simp [word, punct, found, bind, Except.bind, pure, Except.pure, parseBlockContents]

private theorem singleLetBlock {fuel eof : Nat} {openSpan closeSpan letSpan : Span}
    {body : List TokenTree} {stmt : Stmt}
    (parsed : initializedLetPrefix (fuel + 1) closeSpan.startByte (.leaf letSpan (.word "let") :: body) =
      .ok (stmt, [])) :
    Parser.parseExpr (fuel + 6) .expr
      ⟨[.group .brace openSpan closeSpan (.leaf letSpan (.word "let") :: body)], eof⟩ =
      .ok (⟨.block (.mk ⟨openSpan.startByte, closeSpan.endByte⟩ [stmt] none), .operand trivial⟩,
        ⟨[], eof⟩) := by
  let trees : List TokenTree := [.group .brace openSpan closeSpan (.leaf letSpan (.word "let") :: body)]
  let block : Block := .mk ⟨openSpan.startByte, closeSpan.endByte⟩ [stmt] none
  have contents := initializedLetEndsGroup parsed
  have braced : parseBlock (fuel + 3) ⟨trees, eof⟩ = .ok (block, ⟨[], eof⟩) := by
    rw [parseBlock]
    simp [bracedBlock, groupTokens, require, trees, contents, block, bind, Except.bind,
      pure, Except.pure]
  have atom : parseAtom (fuel + 4) .expr ⟨trees, eof⟩ =
      .ok (⟨.block block, trivial⟩, ⟨[], eof⟩) := by
    rw [parseAtom]
    simp [trees, loopLabel, optionalLabel, word, punct, group, groupTokens, braced,
      bind, Except.bind, pure, Except.pure]
  have pre : parsePrefix (fuel + 5) .expr ⟨trees, eof⟩ =
      .ok (⟨.block block, trivial⟩, ⟨[], eof⟩) := by
    rw [parsePrefix]
    simp [trees, punct, atom, isLoopExpr, bind, Except.bind]
    rw [parsePostfix]
    rfl
  change Parser.parseExpr (fuel + 6) .expr ⟨trees, eof⟩ =
    .ok (⟨.block block, .operand trivial⟩, ⟨[], eof⟩)
  rw [Parser.parseExpr]
  have expressionContext : (ExprContext.expr == ExprContext.statement) = false := rfl
  simp [expressionContext, pre, equals, jointPair, punct, bind, Except.bind, pure, Except.pure]

public theorem groupedInitializedLet_iff {eof : Nat} {openSpan closeSpan : Span}
    {trees : List TokenTree} {pat : Pattern} {stmt : Stmt} {expr : Expr}
    (derives : CheckedInitializedLet (8 * eof + 11) closeSpan.startByte trees pat stmt [])
    (enough : patternWeight pat ≤ 8 * eof + 11) :
    parseExprTrees eof [.group .brace openSpan closeSpan trees] = .ok expr ↔
      expr = .block (.mk ⟨openSpan.startByte, closeSpan.endByte⟩ [stmt] none) := by
  have parsed := checkedInitializedLetPrefix_complete derives enough
  cases derives
  have run := singleLetBlock (fuel := 8 * eof + 10) (eof := eof)
    (openSpan := openSpan) (closeSpan := closeSpan) parsed
  simp [parseExprTrees, expression, budget, run, finish, bind, Except.bind,
    pure, Except.pure, Except.map, eq_comm]

end Silmaril.Proofs.Languages.Rust.Grammar
