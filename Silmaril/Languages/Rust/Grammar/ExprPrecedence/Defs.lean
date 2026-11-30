module

public import Silmaril.Languages.Rust.Grammar.Parser
public import Silmaril.Languages.Rust.Token.CompoundPunctuation.Defs
public import Silmaril.Languages.Rust.Grammar.FnTypeParams

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- A leading grouped punctuation leaf, regardless of its spacing. -/
def StartsPunct (ch : Char) (trees : List TokenTree) : Prop :=
  ∃ span spacing rest, trees = .leaf span (.punct ch spacing) :: rest

/-- A call starts with a parenthesis group. -/
def StartsCall (trees : List TokenTree) : Prop :=
  ∃ op cl children rest, trees = .group .paren op cl children :: rest

/-- A method dot is a leading dot except at the start of a joint dot pair. -/
def StartsMethodDot (trees : List TokenTree) : Prop :=
  StartsPunct '.' trees ∧
    ¬ ∃ left right spacing rest,
      trees = .leaf left (.punct '.' .joint) :: .leaf right (.punct '.' spacing) :: rest

/-- The production assignment token excludes joint equality and fat arrow.
Other operators have no production at this precedence in this profile. -/
def AssignmentBoundary (spacing : Spacing) (rest : List TokenTree) : Prop :=
  spacing = .joint → ¬ StartsPunct '=' rest ∧ ¬ StartsPunct '>' rest

inductive AssignmentToken : List TokenTree → List TokenTree → Prop where
  | written {span : Span} {spacing : Spacing} {rest : List TokenTree}
      (boundary : AssignmentBoundary spacing rest) :
      AssignmentToken (.leaf span (.punct '=' spacing) :: rest) rest

/-- No ordinary `mut` and no two-word raw borrow qualifier. -/
def SharedBorrowBoundary (trees : List TokenTree) : Prop :=
  (¬ ∃ span rest, trees = .leaf span (.word "mut") :: rest) ∧
  (¬ ∃ raw qualifier spelling rest, (spelling = "const" ∨ spelling = "mut") ∧
    trees = .leaf raw (.word "raw") :: .leaf qualifier (.word spelling) :: rest)

/-- A complete postfix spine. Each written call uses the supplied
argument-list grammar at its own closing byte. The stop rule leaves every
sibling untouched. Methods with written type arguments are outside this spine. -/
inductive PostfixSpine (Args : Nat → Nat → List TokenTree → List Expr → Prop) :
    Nat → Expr → List TokenTree → Expr → List TokenTree → Prop where
  | stop {fuel : Nat} {expr : Expr} {rest : List TokenTree}
      (noCall : ¬ StartsCall rest)
      (noMethod : ¬ StartsMethodDot rest) :
      PostfixSpine Args (fuel + 1) expr rest expr rest
  | call {fuel : Nat} {receiver expr : Expr} {op cl : Span}
      {children afterCall rest : List TokenTree} {args : List Expr}
      (arguments : Args fuel cl.startByte children args)
      (tail : PostfixSpine Args fuel (.call ⟨receiver.span.startByte, cl.endByte⟩ receiver args)
        afterCall expr rest) :
      PostfixSpine Args (fuel + 1) receiver (.group .paren op cl children :: afterCall) expr rest
  | method {fuel : Nat} {receiver expr : Expr} {dot nameSpan op cl : Span} {spacing : Spacing}
      {spelling : String} {method : Ident} {args : List Expr}
      {children afterCall rest : List TokenTree}
      (name : FnTypeParamIdent nameSpan spelling method)
      (arguments : Args fuel cl.startByte children args)
      (tail : PostfixSpine Args fuel
        (.methodCall ⟨receiver.span.startByte, cl.endByte⟩ receiver dot method none
          ⟨op.startByte, cl.endByte⟩ args) afterCall expr rest) :
      PostfixSpine Args (fuel + 1) receiver
        (.leaf dot (.punct '.' spacing) :: .leaf nameSpan (.word spelling) ::
          .group .paren op cl children :: afterCall) expr rest

/-- Unary operators wrap the entire tighter spine. The atom premise supplies
the existing atom grammar and its exact suffix. -/
inductive TightExprPrefix
    (Atom : Nat → Nat → List TokenTree → Expr → List TokenTree → Prop)
    (Args : Nat → Nat → List TokenTree → List Expr → Prop) (eofByte : Nat) :
    Nat → List TokenTree → Expr → List TokenTree → Prop where
  | atomWithSuffix {fuel : Nat} {trees afterAtom rest : List TokenTree} {atom expr : Expr}
      (noAmp : ¬ StartsPunct '&' trees) (noStar : ¬ StartsPunct '*' trees)
      (head : Atom fuel eofByte trees atom afterAtom)
      (tail : PostfixSpine Args fuel atom afterAtom expr rest) :
      TightExprPrefix Atom Args eofByte (fuel + 1) trees expr rest
  | shared {fuel : Nat} {amp : Span} {spacing : Spacing} {trees rest : List TokenTree}
      {expr : Expr} (boundary : SharedBorrowBoundary trees)
      (operand : TightExprPrefix Atom Args eofByte fuel trees expr rest) :
      TightExprPrefix Atom Args eofByte (fuel + 1) (.leaf amp (.punct '&' spacing) :: trees)
        (.borrow ⟨amp.startByte, expr.span.endByte⟩ .immutable expr) rest
  | mutable {fuel : Nat} {amp mutSpan : Span} {spacing : Spacing} {trees rest : List TokenTree}
      {expr : Expr} (operand : TightExprPrefix Atom Args eofByte fuel trees expr rest) :
      TightExprPrefix Atom Args eofByte (fuel + 1)
        (.leaf amp (.punct '&' spacing) :: .leaf mutSpan (.word "mut") :: trees)
        (.borrow ⟨amp.startByte, expr.span.endByte⟩ .mutable expr) rest
  | rawConst {fuel : Nat} {amp raw qualifier : Span} {spacing : Spacing}
      {trees rest : List TokenTree} {expr : Expr}
      (operand : TightExprPrefix Atom Args eofByte fuel trees expr rest) :
      TightExprPrefix Atom Args eofByte (fuel + 1)
        (.leaf amp (.punct '&' spacing) :: .leaf raw (.word "raw") ::
          .leaf qualifier (.word "const") :: trees)
        (.rawBorrow ⟨amp.startByte, expr.span.endByte⟩ amp raw qualifier .immutable expr) rest
  | rawMut {fuel : Nat} {amp raw qualifier : Span} {spacing : Spacing}
      {trees rest : List TokenTree} {expr : Expr}
      (operand : TightExprPrefix Atom Args eofByte fuel trees expr rest) :
      TightExprPrefix Atom Args eofByte (fuel + 1)
        (.leaf amp (.punct '&' spacing) :: .leaf raw (.word "raw") ::
          .leaf qualifier (.word "mut") :: trees)
        (.rawBorrow ⟨amp.startByte, expr.span.endByte⟩ amp raw qualifier .mutable expr) rest
  | deref {fuel : Nat} {star : Span} {spacing : Spacing} {trees rest : List TokenTree}
      {expr : Expr} (operand : TightExprPrefix Atom Args eofByte fuel trees expr rest) :
      TightExprPrefix Atom Args eofByte (fuel + 1) (.leaf star (.punct '*' spacing) :: trees)
        (.deref ⟨star.startByte, expr.span.endByte⟩ expr) rest

/-- Expression-context assignment spine. The right operand recurses at
expression precedence and the left operand uses the tighter grammar. -/
inductive AssignmentSpine (Tight : Nat → List TokenTree → Expr → List TokenTree → Prop) :
    Nat → List TokenTree → Expr → List TokenTree → Prop where
  | stop {fuel : Nat} {trees rest : List TokenTree} {expr : Expr}
      (lhs : Tight fuel trees expr rest) (noAssign : ¬ ∃ next, AssignmentToken rest next) :
      AssignmentSpine Tight (fuel + 1) trees expr rest
  | assign {fuel : Nat} {trees afterLhs afterEquals rest : List TokenTree} {lhs rhs : Expr}
      (left : Tight fuel trees lhs afterLhs) (equals : AssignmentToken afterLhs afterEquals)
      (right : AssignmentSpine Tight fuel afterEquals rhs rest) :
      AssignmentSpine Tight (fuel + 1) trees
        (.assign ⟨lhs.span.startByte, rhs.span.endByte⟩ lhs rhs) rest

/-- One of the three dot compounds known to the grouped recognizer. -/
def IsDotCompound (kind : CompoundPunctuationKind) : Prop :=
  kind = .dotDot ∨ kind = .dotDotEq ∨ kind = .dotDotDot

/-- The production atom is a delegate, including atom-internal recursion. -/
abbrev ProductionPrecedenceAtom (fuel eofByte : Nat) (trees : List TokenTree) (expr : Expr)
    (rest : List TokenTree) : Prop :=
  Parser.precedenceAtomPrefix fuel eofByte trees = .ok (expr, rest, eofByte)

/-- The production comma list at the closing byte of the argument group. -/
abbrev ProductionPrecedenceArgs (fuel eofByte : Nat) (trees : List TokenTree)
    (args : List Expr) : Prop :=
  Parser.precedenceCallArguments fuel eofByte trees = .ok args

abbrev ProductionTightExprPrefix (eofByte : Nat) :=
  TightExprPrefix ProductionPrecedenceAtom ProductionPrecedenceArgs eofByte

abbrev ScopedExprPrecedence (fuel eofByte : Nat) :=
  AssignmentSpine (ProductionTightExprPrefix eofByte) fuel

/-- Input scope defined by a derivation in the bounded spine grammar. -/
def ExprPrecedenceInput (fuel eofByte : Nat) (trees : List TokenTree) : Prop :=
  ∃ expr rest, ScopedExprPrecedence fuel eofByte trees expr rest

end Silmaril.Languages.Rust.Grammar
