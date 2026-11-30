module

public import Silmaril.Languages.Rust.Source.Defs

/-!
# Rust 2024 source AST

This carrier records unresolved occurrences in source order. It preserves
explicit parentheses, generic arguments, statement semicolons and block tails.
Source-produced node spans cover the first through last significant token,
including delimiters or terminating semicolons where present.
The constructors also support hand-built examples for downstream adapters.
-/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- An identifier occurrence. `text` excludes the optional `r#` prefix,
`raw` records its presence and `span` includes it. -/
structure Ident where
  span : Span
  text : String
  raw : Bool
  deriving DecidableEq, Repr

/-- An unresolved reference lifetime occurrence. `text` is verbatim after the
leading apostrophe, including any `r#` marker. `span` covers the full occurrence
including the apostrophe. -/
structure Lifetime where
  span : Span
  text : String
  deriving DecidableEq, Repr

/-- An unresolved loop label or jump target. `text` is verbatim after the
apostrophe, including any `r#` marker. -/
structure Label where
  apostropheSpan : Span
  nameSpan : Span
  text : String
  deriving DecidableEq, Repr

/-- The label range including the apostrophe. -/
def Label.span (label : Label) : Span :=
  ⟨label.apostropheSpan.startByte, label.nameSpan.endByte⟩

/-- A loop label declaration includes its written colon. -/
structure LoopLabel where
  name : Label
  colonSpan : Span
  deriving DecidableEq, Repr

/-- Source mutability. The immutable case denotes a shared reference in an
ordinary borrow or reference type, or the written `const` in a raw borrow
or raw pointer type. -/
inductive Mutability where
  | immutable
  | mutable
  deriving DecidableEq, Repr

/-- A named binding occurrence. The span starts at `mut` when present. -/
structure Binder where
  span : Span
  name : Ident
  mutability : Mutability
  deriving DecidableEq, Repr

/-- A source pattern in the wildcard, identifier and tuple-struct fragment.
A bare name can resolve as a binding or a path. A tuple-struct head is a single
identifier as written. The comma spans include any trailing comma. -/
inductive Pattern where
  | wildcard (span : Span)
  | ident (name : Ident)
  | mutIdent (mutSpan : Span) (name : Ident)
  | tupleStruct (head : Ident) (openParen : Span) (fields : List Pattern)
      (commas : List Span) (closeParen : Span)
  deriving Repr

/-- The pattern range from its first to its last significant token. -/
def Pattern.span : Pattern → Span
  | .wildcard span => span
  | .ident name => name.span
  | .mutIdent mutSpan name => ⟨mutSpan.startByte, name.span.endByte⟩
  | .tupleStruct head _ _ _ closeParen => ⟨head.span.startByte, closeParen.endByte⟩

/-- A written angle argument clause. `turbofish` records the preceding `::`
when present. `commas` contains all comma spans in order, including a trailing
comma when written. A segment can carry an explicit clause with zero arguments. -/
structure PathArguments (α : Type) where
  turbofish : Option Span
  openAngle : Span
  args : List α
  commas : List Span
  closeAngle : Span
  deriving Repr

/-- Source keywords that can occupy a segment of an expression or type path. -/
inductive PathKeyword where
  | crate
  | self
  | super
  | selfType
  deriving DecidableEq, Repr

/-- The name of a segment in a general source path. -/
inductive PathName where
  | ident (name : Ident)
  | keyword (span : Span) (keyword : PathKeyword)
  deriving DecidableEq, Repr

def PathName.span : PathName → Span
  | .ident name => name.span
  | .keyword span _ => span

/-- A named segment with its optional written generic clause. -/
structure PathSegment (α : Type) (Name : Type := Ident) where
  name : Name
  arguments : Option (PathArguments α)
  deriving Repr

/-- A following segment and the `::` connector immediately before it. -/
structure PathStep (α : Type) (Name : Type := Ident) where
  separator : Span
  segment : PathSegment α Name
  deriving Repr

/-- An unresolved path with at least two identifier segments in source order. -/
structure MultiSegmentPath (α : Type) where
  first : PathSegment α
  second : PathStep α
  rest : List (PathStep α)
  deriving Repr

/-- A path from its optional root through its final segment and arguments.
The source AST uses this carrier for rooted and keyword paths and for the
trait path in a qualification. -/
structure SourcePath (α : Type) where
  span : Span
  leadingColonColon : Option Span
  first : PathSegment α PathName
  rest : List (PathStep α PathName)
  deriving Repr

/-- A qualified path from `<` through its last segment. The optional clause
records the written `as` and trait path. The first step includes the required
`::` after `>`. -/
structure QualifiedPath (α : Type) where
  span : Span
  openAngle : Span
  selfTy : α
  asTrait : Option (Span × SourcePath α)
  closeAngle : Span
  first : PathStep α PathName
  rest : List (PathStep α PathName)
  deriving Repr

/-- An unresolved source type. A single identifier path retains its ordered
type arguments. A reference without a written lifetime carries `none`. -/
inductive Ty where
  | path (span : Span) (name : Ident) (args : List Ty)
  | unit (span : Span)
  | ref (span : Span) (lifetime : Option Lifetime) (mutability : Mutability) (pointee : Ty)
  | multiPath (span : Span) (path : MultiSegmentPath Ty)
  | sourcePath (path : SourcePath Ty)
  | qualifiedPath (path : QualifiedPath Ty)
  | paren (span openParen : Span) (inner : Ty) (closeParen : Span)
  /-- The elements and all written commas, including a trailing comma, are in source order.
  A parsed tuple has at least one element. The empty form uses `unit`. -/
  | tuple (span openParen : Span) (elements : List Ty) (commas : List Span) (closeParen : Span)
  | slice (span openBracket : Span) (element : Ty) (closeBracket : Span)
  /-- The length spelling is the verbatim unsuffixed decimal token, including any underscores. -/
  | array (span openBracket : Span) (element : Ty) (semiSpan lengthSpan : Span) (length : String)
      (closeBracket : Span)
  | rawPtr (span starSpan qualifierSpan : Span) (mutability : Mutability) (pointee : Ty)
  deriving Repr

/-- The source range of the type occurrence. -/
def Ty.span : Ty → Span
  | .path span .. | .unit span | .ref span .. | .multiPath span .. => span
  | .sourcePath source => source.span
  | .qualifiedPath qualified => qualified.span
  | .paren span .. | .tuple span .. | .slice span .. | .array span .. | .rawPtr span .. => span

/-- The numeric literal forms represented by `Expr.numericLit`. -/
inductive NumericLiteralKind where
  | binary
  | octal
  | hexadecimal
  | decimalFloat
  deriving DecidableEq, Repr

mutual

/-- An unresolved source expression. Paths carry explicit type arguments in
source order. Calls retain their callee or receiver expression. The operands of
borrows, dereferences and plain assignments are expressions for later place analysis. -/
inductive Expr where
  | path (span : Span) (name : Ident) (typeArgs : List Ty)
  | unit (span : Span)
  | natLit (span : Span) (digits : String)
  | paren (span : Span) (inner : Expr)
  | borrow (span : Span) (mutability : Mutability) (operand : Expr)
  | deref (span : Span) (operand : Expr)
  | assign (span : Span) (lhs rhs : Expr)
  | block (body : Block)
  | call (span : Span) (callee : Expr) (args : List Expr)
  /-- A method call with the dot and argument group spans. When written, the
  type argument span covers `::<...>`, including both angle brackets. -/
  | methodCall (span : Span) (receiver : Expr) (dotSpan : Span) (method : Ident)
      (typeArgs : Option (Span × List Ty)) (argsSpan : Span) (args : List Expr)
  | multiPath (span : Span) (path : MultiSegmentPath Ty)
  | sourcePath (path : SourcePath Ty)
  | qualifiedPath (path : QualifiedPath Ty)
  /-- A written `&raw const` or `&raw mut` prefix and its unresolved operand.
  The whole span runs from the ampersand through the end of the operand. -/
  | rawBorrow (span ampSpan rawSpan qualifierSpan : Span) (mutability : Mutability)
      (operand : Expr)
  /-- An unsuffixed base-prefixed integer or decimal float with its exact
  token spelling and byte range. Decimal integer tokens use `natLit`. -/
  | numericLit (span : Span) (kind : NumericLiteralKind) (spelling : String)
  | loopExpr (span : Span) (label : Option LoopLabel) (keywordSpan openBrace closeBrace : Span)
      (body : Block)
  | breakExpr (span keywordSpan : Span) (target : Label) (value : Option Expr)
  | continueExpr (span keywordSpan : Span) (target : Label)
  | whileExpr (span : Span) (label : Option LoopLabel) (keywordSpan : Span) (condition : Expr)
      (openBrace closeBrace : Span) (body : Block)
  /-- The pattern is one unmodified identifier, with its original spelling and span. -/
  | forExpr (span : Span) (label : Option LoopLabel) (keywordSpan : Span) (pattern : Ident)
      (inSpan : Span) (iterator : Expr) (openBrace closeBrace : Span) (body : Block)
  | unlabeledBreak (span keywordSpan : Span) (value : Option Expr)
  | unlabeledContinue (keywordSpan : Span)
  | whileLet (span : Span) (label : Option LoopLabel) (whileSpan letSpan : Span)
      (pattern : Pattern) (equalsSpan : Span) (scrutinee : Expr) (openBrace closeBrace : Span)
      (body : Block)
  /-- A `for` with a wildcard, mutable binding or tuple-struct pattern.
  Bare identifiers use `forExpr`. -/
  | forPattern (span : Span) (label : Option LoopLabel) (keywordSpan : Span) (pattern : Pattern)
      (inSpan : Span) (iterator : Expr) (openBrace closeBrace : Span) (body : Block)

/-- A statement with a written semicolon. Each `let` in this fragment has an
initializer. Named bindings can carry a type annotation. -/
inductive Stmt where
  | letBind (span : Span) (binder : Binder) (annotation : Option Ty) (init : Expr)
  | exprSemi (span : Span) (expr : Expr)
  | empty (span : Span)
  /-- An initialized wildcard or tuple-struct pattern. A bare name or
  `mut name` uses `letBind`. -/
  | letPattern (span letSpan : Span) (pattern : Pattern) (equalsSpan : Span) (init : Expr)
      (semiSpan : Span)

/-- A brace-delimited block. An absent tail and an explicit unit tail are
distinct, and expression statements retain their terminating semicolon. -/
inductive Block where
  | mk (span : Span) (stmts : List Stmt) (tail : Option Expr)

end

/-- The span including both braces. -/
def Block.span : Block → Span
  | .mk span .. => span

/-- Statements in source order. -/
def Block.stmts : Block → List Stmt
  | .mk _ stmts _ => stmts

/-- The expression following the last statement, when one is written. -/
def Block.tail : Block → Option Expr
  | .mk _ _ tail => tail

/-- The source range of the expression occurrence. -/
def Expr.span : Expr → Span
  | .path span .. | .unit span | .natLit span .. | .paren span .. | .borrow span ..
  | .deref span .. | .assign span .. | .call span .. | .methodCall span .. | .multiPath span ..
  | .rawBorrow span .. | .numericLit span .. | .loopExpr span ..
  | .breakExpr span .. | .continueExpr span .. | .unlabeledBreak span .. | .unlabeledContinue span
  | .whileExpr span .. | .forExpr span .. | .whileLet span .. | .forPattern span .. => span
  | .sourcePath source => source.span
  | .qualifiedPath qualified => qualified.span
  | .block body => body.span

/-- The statement range including its semicolon. -/
def Stmt.span : Stmt → Span
  | .letBind span .. | .exprSemi span .. | .empty span | .letPattern span .. => span

/-- A function parameter with a named binder and explicit type. -/
structure Param where
  span : Span
  binder : Binder
  ty : Ty

/-- A free function item with ordered type parameters and term parameters.
`returnTy = none` records omission of the return type. -/
structure FnItem where
  span : Span
  name : Ident
  typeParams : List Ident
  params : List Param
  returnTy : Option Ty
  body : Block

/-- A source file of function items in order. Its source-produced span is
the whole byte range, including leading and trailing trivia. -/
structure File where
  span : Span
  items : List FnItem

end Silmaril.Languages.Rust
