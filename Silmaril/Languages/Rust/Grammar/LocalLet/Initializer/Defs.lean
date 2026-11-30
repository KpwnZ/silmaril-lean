module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Type.Defs
public import Silmaril.Languages.Rust.Grammar.Defs

/-!
# Scoped initialized local let expressions

The fragment consists of unit and bare name expressions, with any number
of ordinary shared or mutable borrows. A written semicolon bounds the
expression and remains in its suffix. The index counts expression
constructors along a borrow spine.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- One initializer expression before its written semicolon. The input
retains all delimiter and modifier tokens, including both spans of unit. -/
inductive LetInitializerPrefix : List TokenTree → Expr → List TokenTree → Nat → Prop where
  | unit {openSpan closeSpan semi : Span} {spacing : Spacing} {suffix : List TokenTree} :
      LetInitializerPrefix
        (.group .paren openSpan closeSpan [] :: .leaf semi (.punct ';' spacing) :: suffix)
        (.unit ⟨openSpan.startByte, closeSpan.endByte⟩) (.leaf semi (.punct ';' spacing) :: suffix) 1
  | named {span semi : Span} {spelling : String} {name : Ident}
      {spacing : Spacing} {suffix : List TokenTree} :
      FnTypeParamIdent span spelling name →
      LetInitializerPrefix
        (.leaf span (.word spelling) :: .leaf semi (.punct ';' spacing) :: suffix)
        (.path span name []) (.leaf semi (.punct ';' spacing) :: suffix) 1
  | shared {amp : Span} {spacing : Spacing} {input rest : List TokenTree}
      {operand : Expr} {depth : Nat} :
      LetInitializerPrefix input operand rest depth →
      LetInitializerPrefix (.leaf amp (.punct '&' spacing) :: input)
        (.borrow ⟨amp.startByte, operand.span.endByte⟩ .immutable operand) rest (depth + 1)
  | mutable {amp mutSpan : Span} {spacing : Spacing} {input rest : List TokenTree}
      {operand : Expr} {depth : Nat} :
      LetInitializerPrefix input operand rest depth →
      LetInitializerPrefix (.leaf amp (.punct '&' spacing) :: .leaf mutSpan (.word "mut") :: input)
        (.borrow ⟨amp.startByte, operand.span.endByte⟩ .mutable operand) rest (depth + 1)

/-- Initialized statement grammar with independent pattern, type, and
expression premises. The type and expression depth bounds are separate
from the enclosing pattern weight bound. -/
abbrev BorrowInitializedLet (fuel eofByte : Nat) (adequate : Nat → Prop) :=
  InitializedLetPrefix (ScopedLetType eofByte (· ≤ fuel))
    (fun _ input expr rest => ∃ depth, LetInitializerPrefix input expr rest depth ∧ adequate depth)
    eofByte

/-- Statement grammar at the actual production fuel, including the two
units of expression overhead beyond the initializer's constructor depth. -/
abbrev CheckedInitializedLet (fuel eofByte : Nat) :=
  BorrowInitializedLet fuel eofByte (fun depth => depth + 2 ≤ fuel)

end Silmaril.Languages.Rust.Grammar
