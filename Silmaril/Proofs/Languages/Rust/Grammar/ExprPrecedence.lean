module

public import Silmaril.Languages.Rust.Grammar.Defs
public import Silmaril.Languages.Rust.Grammar.ExprPrecedence.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Token.CompoundPunctuation.Thms

namespace Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser

private theorem punct_none {ch : Char} {trees : List TokenTree} {eof : Nat}
    (h : ¬ StartsPunct ch trees) : punct ch ⟨trees, eof⟩ = none := by
  unfold punct
  split
  · rename_i _ span candidate spacing rest eq
    split
    · rename_i same
      have : candidate = ch := by simpa using same
      subst candidate
      exact (h ⟨span, spacing, rest, eq⟩).elim
    · rfl
  · rfl

private theorem jointPair_none {first second : Char} {trees : List TokenTree} {eof : Nat}
    (h : ¬ ∃ left right spacing rest,
      trees = .leaf left (.punct first .joint) :: .leaf right (.punct second spacing) :: rest) :
    jointPair first second ⟨trees, eof⟩ = none := by
  unfold jointPair
  split
  · rename_i _ left a right b spacing rest eq
    split
    · rename_i same
      simp at same
      obtain ⟨rfl, rfl⟩ := same
      exact (h ⟨left, right, spacing, rest, eq⟩).elim
    · rfl
  · rfl

private theorem methodDot_none {trees : List TokenTree} {eof : Nat}
    (h : ¬ StartsMethodDot trees) : methodDot ⟨trees, eof⟩ = none := by
  by_cases written : StartsPunct '.' trees
  · have glued : ∃ left right spacing rest,
        trees = .leaf left (.punct '.' .joint) :: .leaf right (.punct '.' spacing) :: rest := by
      exact Classical.byContradiction (fun absent => h ⟨written, absent⟩)
    obtain ⟨left, right, spacing, rest, rfl⟩ := glued
    simp [methodDot, jointPair]
  · unfold methodDot
    split <;> first | rfl | exact punct_none written

private theorem paren_none {trees : List TokenTree} {eof : Nat}
    (h : ¬ StartsCall trees) :
    group .paren ⟨trees, eof⟩ = none := by
  unfold group groupTokens
  split
  · rename_i _ delimiter op cl children rest eq
    split
    · rename_i same
      have : delimiter = .paren := by simpa using same
      subst delimiter
      exact (h ⟨op, cl, children, rest, eq⟩).elim
    · rfl
  · rfl

private theorem assignment_written {trees rest : List TokenTree} (eof : Nat)
    (h : AssignmentToken trees rest) : ∃ span, equals ⟨trees, eof⟩ = some (span, ⟨rest, eof⟩) := by
  cases h with
  | @written span spacing rest boundary =>
    refine ⟨span, ?_⟩
    cases spacing with
    | alone => simp [equals, jointPair, punct]
    | joint =>
      obtain ⟨noEq, noArrow⟩ := boundary rfl
      have blocked (ch : Char) (clear : ¬ StartsPunct ch rest) :
          jointPair '=' ch ⟨.leaf span (.punct '=' .joint) :: rest, eof⟩ = none := by
        apply jointPair_none
        rintro ⟨left, right, rs, suffix, written⟩
        injection written with _ tail
        exact clear ⟨right, rs, suffix, tail⟩
      simp [equals, blocked '=' noEq, blocked '>' noArrow, punct]

private theorem equals_none {trees : List TokenTree} {eof : Nat}
    (h : ¬ ∃ rest, AssignmentToken trees rest) : equals ⟨trees, eof⟩ = none := by
  unfold equals
  split
  · rfl
  · rename_i unfused
    apply punct_none
    rintro ⟨span, spacing, rest, rfl⟩
    refine h ⟨rest, .written ?_⟩
    intro joint
    subst spacing
    constructor
    · rintro ⟨r, s, tail, rfl⟩
      simp [jointPair] at unfused
    · rintro ⟨r, s, tail, rfl⟩
      simp [jointPair] at unfused

private theorem sharedModifiers {trees : List TokenTree} {eof : Nat}
    (h : SharedBorrowBoundary trees) :
    rawBorrowModifiers ⟨trees, eof⟩ = none ∧ mutability ⟨trees, eof⟩ = (.immutable, ⟨trees, eof⟩) := by
  obtain ⟨notMut, notRaw⟩ := h
  have word_none (text : String) (trees : List TokenTree)
      (clear : ¬ ∃ span rest, trees = .leaf span (.word text) :: rest) :
      word text ⟨trees, eof⟩ = none := by
    unfold word
    split
    · rename_i _ span spelling rest eq
      split
      · rename_i same
        have : spelling = text := by simpa using same
        subst spelling
        exact (clear ⟨span, rest, eq⟩).elim
      · rfl
    · rfl
  refine ⟨?_, by simp [mutability, word_none "mut" trees notMut]⟩
  by_cases raw : ∃ span rest, trees = .leaf span (.word "raw") :: rest
  · obtain ⟨span, rest, rfl⟩ := raw
    have clear (spelling : String) (q : spelling = "const" ∨ spelling = "mut") :
        ¬ ∃ qual suffix, rest = .leaf qual (.word spelling) :: suffix := by
      rintro ⟨qual, suffix, rfl⟩
      exact notRaw ⟨span, qual, spelling, suffix, q, rfl⟩
    have first : word "raw" ⟨.leaf span (.word "raw") :: rest, eof⟩ =
        some (span, ⟨rest, eof⟩) := rfl
    simp [rawBorrowModifiers, first, word_none "const" rest (clear _ (.inl rfl)),
      word_none "mut" rest (clear _ (.inr rfl)), bind, Option.bind, pure]
  · simp [rawBorrowModifiers, word_none "raw" trees raw, bind, Option.bind]

private theorem ident_written {s : Span} {spelling : String} {name : Ident} {trees : List TokenTree}
    (h : FnTypeParamIdent s spelling name) (eof : Nat) :
    identifier ⟨.leaf s (.word spelling) :: trees, eof⟩ = .ok (name, ⟨trees, eof⟩) := by
  cases h <;> simp [identifier, *]

private theorem atom_written {fuel eof : Nat} {trees rest : List TokenTree} {expr : Expr}
    (h : ProductionPrecedenceAtom fuel eof trees expr rest) :
    ∃ valid : IsNonAssignment expr, parseAtom fuel .expr ⟨trees, eof⟩ =
      .ok (⟨expr, valid⟩, ⟨rest, eof⟩) := by
  unfold ProductionPrecedenceAtom precedenceAtomPrefix at h
  cases found : parseAtom fuel .expr ⟨trees, eof⟩ with
  | error => simp [found, bind, Except.bind] at h
  | ok value =>
    obtain ⟨⟨atom, valid⟩, ⟨suffix, offset⟩⟩ := value
    simp [found, bind, Except.bind, pure, Except.pure] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨valid, rfl⟩

private theorem postfix_written {fuel eof : Nat} {trees rest : List TokenTree} {expr : Expr}
    {receiver : Expr} (h : PostfixSpine ProductionPrecedenceArgs fuel receiver trees expr rest)
    (receiverValid : IsNonAssignment receiver) :
    ∃ valid : IsNonAssignment expr, parsePostfix fuel ⟨receiver, receiverValid⟩ ⟨trees, eof⟩ =
      .ok (⟨expr, valid⟩, ⟨rest, eof⟩) := by
  induction h with
  | stop noCall noMethod =>
    exact ⟨receiverValid, by
      simp [parsePostfix, paren_none noCall, methodDot_none noMethod, pure, Except.pure]⟩
  | call arguments tail ih =>
    obtain ⟨valid, found⟩ := ih trivial
    refine ⟨valid, ?_⟩
    unfold ProductionPrecedenceArgs precedenceCallArguments at arguments
    simp [parsePostfix, group, groupTokens, arguments, found, bind, Except.bind]
  | @method fuel receiver expr dot nameSpan op cl spacing spelling method args children afterCall rest
      name arguments tail ih =>
    have noTurbofish : colonColon ⟨.group .paren op cl children :: afterCall, eof⟩ = none := by
      cases afterCall <;> rfl
    obtain ⟨valid, found⟩ := ih trivial
    refine ⟨valid, ?_⟩
    unfold ProductionPrecedenceArgs precedenceCallArguments at arguments
    simp [parsePostfix, methodDot, jointPair, punct, ident_written name, noTurbofish,
       group, groupTokens, require, arguments, found, bind, Except.bind,
      pure, Except.pure]

private theorem tight_written {fuel eof : Nat} {trees rest : List TokenTree} {expr : Expr}
    (h : ProductionTightExprPrefix eof fuel trees expr rest) :
    ∃ valid : IsNonAssignment expr, parsePrefix fuel .expr ⟨trees, eof⟩ =
      .ok (⟨expr, valid⟩, ⟨rest, eof⟩) := by
  induction h with
  | atomWithSuffix noAmp noStar atom spine =>
    obtain ⟨valid, found⟩ := atom_written atom
    obtain ⟨outValid, output⟩ := postfix_written (eof := eof) spine valid
    exact ⟨outValid, by simp [parsePrefix, show (ExprContext.expr == .statement) = false from rfl,
      punct_none noAmp, punct_none noStar, found, output,
      bind, Except.bind]⟩
  | shared boundary operand ih =>
    obtain ⟨valid, found⟩ := ih
    obtain ⟨notRaw, immutable⟩ := sharedModifiers (eof := eof) boundary
    exact ⟨trivial, by simp [parsePrefix, punct, notRaw, immutable, found, ExprContext.operand,
      bind, Except.bind, pure, Except.pure]⟩
  | mutable operand ih =>
    obtain ⟨valid, found⟩ := ih
    exact ⟨trivial, by simp [parsePrefix, punct, rawBorrowModifiers, mutability, word, found,
      ExprContext.operand, bind, Option.bind, Except.bind, pure, Except.pure]⟩
  | rawConst operand ih =>
    obtain ⟨valid, found⟩ := ih
    exact ⟨trivial, by simp [parsePrefix, punct, rawBorrowModifiers, word, found,
      ExprContext.operand, bind, Option.bind, Except.bind, pure, Except.pure]⟩
  | rawMut operand ih =>
    obtain ⟨valid, found⟩ := ih
    exact ⟨trivial, by simp [parsePrefix, punct, rawBorrowModifiers, word, found,
      ExprContext.operand, bind, Option.bind, Except.bind, pure, Except.pure]⟩
  | deref operand ih =>
    obtain ⟨valid, found⟩ := ih
    exact ⟨trivial, by simp [parsePrefix, punct, found, ExprContext.operand,
      bind, Except.bind, pure, Except.pure]⟩

private theorem assignment_written_expr {fuel eof : Nat} {trees rest : List TokenTree} {expr : Expr}
    (h : ScopedExprPrecedence fuel eof trees expr rest) :
    ∃ valid : RightAssociated expr, Parser.parseExpr fuel .expr ⟨trees, eof⟩ =
      .ok (⟨expr, valid⟩, ⟨rest, eof⟩) := by
  induction h with
  | stop lhs noAssign =>
    obtain ⟨valid, found⟩ := tight_written lhs
    exact ⟨.operand valid, by simp [Parser.parseExpr, show (ExprContext.expr == .statement) = false from rfl, found, equals_none noAssign,
      bind, Except.bind, pure, Except.pure]⟩
  | assign lhs operator rhs ih =>
    obtain ⟨valid, found⟩ := tight_written lhs
    obtain ⟨span, equalsWritten⟩ := assignment_written eof operator
    obtain ⟨rightValid, rightFound⟩ := ih
    exact ⟨.assign valid rightValid, by simp [Parser.parseExpr, show (ExprContext.expr == .statement) = false from rfl, found, equalsWritten, rightFound,
      ExprContext.operand, bind, Except.bind, pure, Except.pure]⟩

public theorem localLetInitPrefix_of_precedence {fuel eof : Nat} {trees rest : List TokenTree}
    {expr : Expr} (h : ScopedExprPrecedence fuel eof trees expr rest) :
    localLetInitPrefix fuel eof trees = .ok (expr, rest) := by
  obtain ⟨_, found⟩ := assignment_written_expr h
  simp [localLetInitPrefix, found, bind, Except.bind, pure, Except.pure]

public theorem localLetInitPrefix_iff_precedence {fuel eof : Nat} {trees rest : List TokenTree}
    {expr : Expr} (scope : ExprPrecedenceInput fuel eof trees) :
    localLetInitPrefix fuel eof trees = .ok (expr, rest) ↔
      ScopedExprPrecedence fuel eof trees expr rest := by
  refine ⟨?_, localLetInitPrefix_of_precedence⟩
  intro found
  obtain ⟨out, suffix, derives⟩ := scope
  rw [localLetInitPrefix_of_precedence derives] at found
  cases found
  exact derives

public theorem parseExprTrees_of_precedence {eof : Nat} {trees rest : List TokenTree} {expr : Expr}
    (derives : ScopedExprPrecedence (8 * eof + 16) eof trees expr rest) :
    parseExprTrees eof trees = match rest with
      | [] => .ok expr
      | first :: _ => .error ⟨.parse, .trailingInput, first.span, none, "trailing input"⟩ := by
  obtain ⟨_, found⟩ := assignment_written_expr derives
  cases rest <;> simp [parseExprTrees, expression, budget, found, finish, Cursor.span, diagnostic,
    bind, Except.bind, pure, Except.pure, Except.map]

public theorem longestDotStopsPrecedence {trees suffix : List TokenTree}
    {punctuation : CompoundPunctuation}
    (found : parseCompoundPunctuationPrefix trees = some (punctuation, suffix))
    (kind : IsDotCompound punctuation.kind) :
    (∀ fuel expr, PostfixSpine ProductionPrecedenceArgs (fuel + 1) expr trees expr trees) ∧
      ¬ ∃ next, AssignmentToken trees next := by
  have written := parseCompoundPunctuationPrefix_iff.mp found
  have stops {l r : Span} {spacing : Spacing} {tail : List TokenTree} :
      let input := TokenTree.leaf l (.punct '.' .joint) :: TokenTree.leaf r (.punct '.' spacing) :: tail
      (∀ fuel expr, PostfixSpine ProductionPrecedenceArgs (fuel + 1) expr input expr input) ∧
        ¬ ∃ next, AssignmentToken input next := by
    dsimp
    constructor
    · intro fuel expr
      apply PostfixSpine.stop
      · simp [StartsCall]
      · rintro ⟨_, noJoint⟩
        exact noJoint ⟨l, r, spacing, tail, rfl⟩
    · rintro ⟨next, assignment⟩
      cases assignment
  cases written <;> first | exact stops | simp [IsDotCompound] at kind

end Silmaril.Proofs.Languages.Rust.Grammar.ExprPrecedence
