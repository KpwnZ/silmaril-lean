module

public import Silmaril.Languages.Rust.Syntax.Defs
public import Silmaril.Languages.Rust.Token.CompoundPunctuation.Defs

@[expose] public section

namespace Silmaril.Languages.Rust

inductive RangeOperatorKind where
  | exclusive
  | inclusive
  deriving DecidableEq, Repr

/-- The original grouped punctuation leaves of a range operator. -/
structure RangeOperator where
  kind : RangeOperatorKind
  leftSpan : Span
  rightSpan : Span
  middleSpan : Option Span
  rightSpacing : Spacing
  deriving DecidableEq, Repr

def RangeOperator.span (operator : RangeOperator) : Span :=
  ⟨operator.leftSpan.startByte, operator.rightSpan.endByte⟩

/-- A range with source ASTs for its written endpoints. -/
structure RangeExpr where
  start : Option Expr
  operator : RangeOperator
  stop : Option Expr

def RangeExpr.span (range : RangeExpr) : Span :=
  ⟨range.start.elim range.operator.span.startByte (·.span.startByte),
    range.stop.elim range.operator.span.endByte (·.span.endByte)⟩

/-- Expression-context syntax with a caller-selected range layer.
A range can appear on the right assignment spine. Tight operands are
legacy expressions, including the children of parentheses and calls. -/
inductive RangeEnabledExpr where
  | operand (expr : Expr)
  | range (expr : RangeExpr)
  | assign (span : Span) (lhs : Expr) (rhs : RangeEnabledExpr)

def RangeEnabledExpr.span : RangeEnabledExpr → Span
  | .operand expr => expr.span
  | .range expr => expr.span
  | .assign span _ _ => span

/-- The expression policy chosen by the caller at this entry. -/
inductive ExprSelection where
  | legacy
  | ranges

def ExprSelection.Result : ExprSelection → Type
  | .legacy => Expr
  | .ranges => RangeEnabledExpr

end Silmaril.Languages.Rust
