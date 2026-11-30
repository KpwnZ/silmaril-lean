module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Body.Defs

/-!
# Initialized let bodies with a final expression

A scoped body ends at grouped EOF after its declarations, after a final
expression, or after that expression and its written semicolon. The final
expression uses the same bare-name, unit, and ordinary borrow vocabulary
as the checked local initializer. Its tokens need no terminator witness.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- A legacy expression in the final slot. The index counts constructors. -/
inductive LetBodyTailExpr : List TokenTree → Expr → Nat → Prop where
  | unit {openSpan closeSpan : Span} :
      LetBodyTailExpr [.group .paren openSpan closeSpan []]
        (.unit ⟨openSpan.startByte, closeSpan.endByte⟩) 1
  | named {span : Span} {spelling : String} {name : Ident} :
      FnTypeParamIdent span spelling name →
      LetBodyTailExpr [.leaf span (.word spelling)] (.path span name []) 1
  | shared {amp : Span} {spacing : Spacing} {trees : List TokenTree}
      {operand : Expr} {depth : Nat} :
      LetBodyTailExpr trees operand depth →
      LetBodyTailExpr (.leaf amp (.punct '&' spacing) :: trees)
        (.borrow ⟨amp.startByte, operand.span.endByte⟩ .immutable operand) (depth + 1)
  | mutable {amp mutSpan : Span} {spacing : Spacing} {trees : List TokenTree}
      {operand : Expr} {depth : Nat} :
      LetBodyTailExpr trees operand depth →
      LetBodyTailExpr (.leaf amp (.punct '&' spacing) :: .leaf mutSpan (.word "mut") :: trees)
        (.borrow ⟨amp.startByte, operand.span.endByte⟩ .mutable operand) (depth + 1)

/-- The written ending determines whether the final expression is a tail
or a statement. -/
inductive LetBodyEnding where
  | empty
  | tail (expr : Expr) (depth : Nat)
  | terminated (expr : Expr) (depth : Nat) (semicolon : Span)

/-- The complete remaining sibling list after the final declaration. -/
inductive LetBodyEnd : List TokenTree → LetBodyEnding → Prop where
  | empty : LetBodyEnd [] .empty
  | tail {trees : List TokenTree} {expr : Expr} {depth : Nat} :
      LetBodyTailExpr trees expr depth → LetBodyEnd trees (.tail expr depth)
  | terminated {trees : List TokenTree} {expr : Expr} {depth : Nat} {span : Span}
      {spacing : Spacing} :
      LetBodyTailExpr trees expr depth →
      LetBodyEnd (trees ++ [.leaf span (.punct ';' spacing)]) (.terminated expr depth span)

/-- Declarations in source order followed by one complete ending. -/
inductive InitializedLetBodyWithTail (eofByte : Nat) :
    List TokenTree → List LetBodyEntry → LetBodyEnding → Prop where
  | finish {trees : List TokenTree} {ending : LetBodyEnding} :
      LetBodyEnd trees ending → InitializedLetBodyWithTail eofByte trees [] ending
  | cons {trees rest : List TokenTree} {entry : LetBodyEntry} {entries : List LetBodyEntry}
      {ending : LetBodyEnding} :
      LetBodyDeclaration eofByte trees entry rest →
      InitializedLetBodyWithTail eofByte rest entries ending →
      InitializedLetBodyWithTail eofByte trees (entry :: entries) ending

/-- The statement carrier of a written final semicolon, when present. -/
def LetBodyEnding.statements : LetBodyEnding → List Stmt
  | .terminated expr _ semi => [.exprSemi ⟨expr.span.startByte, semi.endByte⟩ expr]
  | _ => []

/-- Only the final expression without a semicolon becomes a tail. -/
def LetBodyEnding.tailExpr : LetBodyEnding → Option Expr
  | .tail expr _ => some expr
  | _ => none

/-- Ending fuel includes one body step above expression fuel. A terminated
expression also recurses on EOF within the same child budget. -/
def LetBodyEnding.requiredFuel : LetBodyEnding → Nat
  | .empty => 1
  | .tail _ depth | .terminated _ depth _ => depth + 3

/-- Sufficient fuel at the body layer for the declarations and ending. -/
def initializedLetBodyWithTailFuel (entries : List LetBodyEntry) (ending : LetBodyEnding) : Nat :=
  entries.foldr (fun entry rest => max entry.requiredFuel rest + 1) ending.requiredFuel

end Silmaril.Languages.Rust.Grammar
