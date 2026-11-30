module

public import Silmaril.Languages.Rust.Grammar.ExprPrecedence.Defs

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- One of the longest dot compounds, including the excluded ellipsis.
A written prefix commits the selected production to the range slot. -/
def RangeDotPrefix (trees : List TokenTree) : Prop :=
  ∃ written suffix, CompoundPunctuationPrefix trees written suffix ∧ IsDotCompound written.kind

/-- The lower endpoint, parsed at the existing tighter precedence. -/
inductive SelectedRangeStart (fuel eofByte : Nat) :
    List TokenTree → Option Expr → List TokenTree → Prop where
  | omitted {trees : List TokenTree} : SelectedRangeStart fuel eofByte trees none trees
  | written {trees dots : List TokenTree} {start : Expr}
      (noDot : ¬ RangeDotPrefix trees)
      (tight : ProductionTightExprPrefix eofByte fuel trees start dots) :
      SelectedRangeStart fuel eofByte trees (some start) dots

/-- The upper endpoint must finish at a declared boundary. A missing one is
allowed for an exclusive operator. A second dot compound cannot start it. -/
inductive SelectedRangeEnd (fuel eofByte : Nat) (operator : RangeOperator) :
    List TokenTree → Option Expr → List TokenTree → Prop where
  | omitted {trees : List TokenTree} (exclusive : operator.kind = .exclusive)
      (boundary : RangeBoundary trees) : SelectedRangeEnd fuel eofByte operator trees none trees
  | written {trees rest : List TokenTree} {stop : Expr}
      (notBoundary : ¬ RangeBoundary trees) (noDot : ¬ RangeDotPrefix trees)
      (tight : ProductionTightExprPrefix eofByte fuel trees stop rest)
      (boundary : RangeBoundary rest) : SelectedRangeEnd fuel eofByte operator trees (some stop) rest

/-- Expression-context assignment above a single range slot. Atom and argument
delegates and the tighter and assignment-token grammars come from #6519. -/
inductive SelectedExprPrefix (eofByte : Nat) :
    Nat → List TokenTree → RangeEnabledExpr → List TokenTree → Prop where
  | operand {fuel : Nat} {trees rest : List TokenTree} {expr : Expr}
      (noLeadingDot : ¬ RangeDotPrefix trees) (tight : ProductionTightExprPrefix eofByte fuel trees expr rest)
      (noFollowingDot : ¬ RangeDotPrefix rest) (noAssign : ¬ ∃ suffix, AssignmentToken rest suffix) :
      SelectedExprPrefix eofByte (fuel + 1) trees (.operand expr) rest
  | assign {fuel : Nat} {trees afterLhs afterEquals rest : List TokenTree} {lhs : Expr}
      {rhs : RangeEnabledExpr} (noLeadingDot : ¬ RangeDotPrefix trees)
      (tight : ProductionTightExprPrefix eofByte fuel trees lhs afterLhs)
      (noFollowingDot : ¬ RangeDotPrefix afterLhs) (equals : AssignmentToken afterLhs afterEquals)
      (right : SelectedExprPrefix eofByte fuel afterEquals rhs rest) :
      SelectedExprPrefix eofByte (fuel + 1) trees
        (.assign ⟨lhs.span.startByte, rhs.span.endByte⟩ lhs rhs) rest
  | range {fuel : Nat} {trees dots afterOperator rest : List TokenTree}
      {start stop : Option Expr} {operator : RangeOperator}
      (lhs : SelectedRangeStart fuel eofByte trees start dots)
      (written : RangeOperatorPrefix dots operator afterOperator)
      (rhs : SelectedRangeEnd fuel eofByte operator afterOperator stop rest) :
      SelectedExprPrefix eofByte (fuel + 1) trees (.range ⟨start, operator, stop⟩) rest

/-- A derivable input at the supplied production fuel. -/
def SelectedExprInput (fuel eofByte : Nat) (trees : List TokenTree) : Prop :=
  ∃ expr rest, SelectedExprPrefix eofByte fuel trees expr rest

end Silmaril.Languages.Rust.Grammar
