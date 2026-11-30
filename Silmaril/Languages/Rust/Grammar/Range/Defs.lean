module

public import Silmaril.Languages.Rust.Syntax.Range

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- Written range punctuation at an established token boundary. -/
inductive RangeOperatorPrefix :
    List TokenTree → RangeOperator → List TokenTree → Prop where
  | exclusive {left right : Span} {spacing : Spacing} {rest : List TokenTree}
      (boundary : ¬ DotDotContinuation spacing rest) :
      RangeOperatorPrefix
        (.leaf left (.punct '.' .joint) :: .leaf right (.punct '.' spacing) :: rest)
        ⟨.exclusive, left, right, none, spacing⟩ rest
  | inclusive {left middle right : Span} {spacing : Spacing} {rest : List TokenTree} :
      RangeOperatorPrefix
        (.leaf left (.punct '.' .joint) :: .leaf middle (.punct '.' .joint) ::
          .leaf right (.punct '=' spacing) :: rest)
        ⟨.inclusive, left, right, some middle, spacing⟩ rest

/-- One unsuffixed decimal leaf, when present. -/
inductive RangeEndpointPrefix : List TokenTree → Option Expr → List TokenTree → Prop where
  | decimal {span : Span} {digits : String} {rest : List TokenTree} :
      RangeEndpointPrefix (.leaf span (.decimal digits) :: rest) (some (.natLit span digits)) rest
  | omitted {trees : List TokenTree}
      (noDecimal : ¬ ∃ span digits rest, trees = .leaf span (.decimal digits) :: rest) :
      RangeEndpointPrefix trees none trees

/-- The bounded expression can stop at EOF or a list/statement separator.
The caller retains that separator. -/
inductive RangeBoundary : List TokenTree → Prop where
  | eof : RangeBoundary []
  | comma {span : Span} {spacing : Spacing} {rest : List TokenTree} :
      RangeBoundary (.leaf span (.punct ',' spacing) :: rest)
  | semi {span : Span} {spacing : Spacing} {rest : List TokenTree} :
      RangeBoundary (.leaf span (.punct ';' spacing) :: rest)

inductive RangeExprPrefix : List TokenTree → RangeExpr → List TokenTree → Prop where
  | range {trees beforeOperator afterOperator rest : List TokenTree} {start stop : Option Expr}
      {operator : RangeOperator}
      (lhs : RangeEndpointPrefix trees start beforeOperator)
      (written : RangeOperatorPrefix beforeOperator operator afterOperator)
      (rhs : RangeEndpointPrefix afterOperator stop rest)
      (endRequired : operator.kind = .inclusive → stop.isSome = true)
      (boundary : RangeBoundary rest) :
      RangeExprPrefix trees ⟨start, operator, stop⟩ rest

end Silmaril.Languages.Rust.Grammar
