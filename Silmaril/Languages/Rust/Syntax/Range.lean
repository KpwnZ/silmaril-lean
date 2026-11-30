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

/-- A range in the opt-in expression fragment, with source ASTs for its written
endpoints. The checked parser supplies bare decimal literals as endpoints. -/
structure RangeExpr where
  start : Option Expr
  operator : RangeOperator
  stop : Option Expr

def RangeExpr.span (range : RangeExpr) : Span :=
  ⟨range.start.elim range.operator.span.startByte (·.span.startByte),
    range.stop.elim range.operator.span.endByte (·.span.endByte)⟩

end Silmaril.Languages.Rust
