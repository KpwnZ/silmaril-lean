module

public import Silmaril.Languages.Rust.Token.Defs

/-! # Selected compound punctuation over grouped Rust source tokens -/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- Supported compound punctuation spellings. -/
inductive CompoundPunctuationKind where
  | fatArrow
  | starEq
  | plusEq
  | dotDot
  | dotDotDot
  | dotDotEq
  deriving DecidableEq, Repr

def CompoundPunctuationKind.spelling : CompoundPunctuationKind → String
  | .fatArrow => "=>"
  | .starEq => "*="
  | .plusEq => "+="
  | .dotDot => ".."
  | .dotDotDot => "..."
  | .dotDotEq => "..="

def CompoundPunctuationKind.width : CompoundPunctuationKind → Nat
  | .dotDotDot | .dotDotEq => 3
  | .fatArrow | .starEq | .plusEq | .dotDot => 2

/-- The first and any middle leaf are joint. The final leaf's spacing
describes its original relation to the next raw lexeme. -/
structure CompoundPunctuation where
  kind : CompoundPunctuationKind
  leftSpan : Span
  rightSpan : Span
  rightSpacing : Spacing
  middleSpan : Option Span := none
  deriving DecidableEq, Repr

/-- From the start of the first leaf to the end of the last leaf. -/
def CompoundPunctuation.span (punctuation : CompoundPunctuation) : Span :=
  ⟨punctuation.leftSpan.startByte, punctuation.rightSpan.endByte⟩

/-- The pinned continuations that extend `..` by one grouped leaf. -/
inductive DotDotContinuation : Spacing → List TokenTree → Prop where
  | dot {span : Span} {spacing : Spacing} {rest : List TokenTree} :
      DotDotContinuation .joint (.leaf span (.punct '.' spacing) :: rest)
  | equals {span : Span} {spacing : Spacing} {rest : List TokenTree} :
      DotDotContinuation .joint (.leaf span (.punct '=' spacing) :: rest)

/-- The longest written prefix in the supported family, preserving each
leaf span, final spacing and the original suffix. -/
inductive CompoundPunctuationPrefix :
    List TokenTree → CompoundPunctuation → List TokenTree → Prop where
  | fatArrow {left right : Span} {spacing : Spacing} {rest : List TokenTree} :
      CompoundPunctuationPrefix (.leaf left (.punct '=' .joint) :: .leaf right (.punct '>' spacing) :: rest)
        ⟨.fatArrow, left, right, spacing, none⟩ rest
  | starEq {left right : Span} {spacing : Spacing} {rest : List TokenTree} :
      CompoundPunctuationPrefix (.leaf left (.punct '*' .joint) :: .leaf right (.punct '=' spacing) :: rest)
        ⟨.starEq, left, right, spacing, none⟩ rest
  | plusEq {left right : Span} {spacing : Spacing} {rest : List TokenTree} :
      CompoundPunctuationPrefix (.leaf left (.punct '+' .joint) :: .leaf right (.punct '=' spacing) :: rest)
        ⟨.plusEq, left, right, spacing, none⟩ rest
  | dotDotDot {left middle right : Span} {spacing : Spacing} {rest : List TokenTree} :
      CompoundPunctuationPrefix
        (.leaf left (.punct '.' .joint) :: .leaf middle (.punct '.' .joint) ::
          .leaf right (.punct '.' spacing) :: rest)
        ⟨.dotDotDot, left, right, spacing, some middle⟩ rest
  | dotDotEq {left middle right : Span} {spacing : Spacing} {rest : List TokenTree} :
      CompoundPunctuationPrefix
        (.leaf left (.punct '.' .joint) :: .leaf middle (.punct '.' .joint) ::
          .leaf right (.punct '=' spacing) :: rest)
        ⟨.dotDotEq, left, right, spacing, some middle⟩ rest
  | dotDot {left right : Span} {spacing : Spacing} {rest : List TokenTree}
      (boundary : ¬ DotDotContinuation spacing rest) :
      CompoundPunctuationPrefix (.leaf left (.punct '.' .joint) :: .leaf right (.punct '.' spacing) :: rest)
        ⟨.dotDot, left, right, spacing, none⟩ rest

/-- Recognize one supported compound at a sibling boundary. This bounded
lookup inspects at most three leaves and checks for both pinned continuations
before returning two dots. A joint final leaf can precede an untouched sibling. -/
def parseCompoundPunctuationPrefix :
    List TokenTree → Option (CompoundPunctuation × List TokenTree)
  | .leaf left (.punct '=' .joint) :: .leaf right (.punct '>' spacing) :: rest =>
    some (⟨.fatArrow, left, right, spacing, none⟩, rest)
  | .leaf left (.punct '*' .joint) :: .leaf right (.punct '=' spacing) :: rest =>
    some (⟨.starEq, left, right, spacing, none⟩, rest)
  | .leaf left (.punct '+' .joint) :: .leaf right (.punct '=' spacing) :: rest =>
    some (⟨.plusEq, left, right, spacing, none⟩, rest)
  | .leaf left (.punct '.' .joint) :: .leaf middle (.punct '.' .joint) ::
      .leaf right (.punct '.' spacing) :: rest =>
    some (⟨.dotDotDot, left, right, spacing, some middle⟩, rest)
  | .leaf left (.punct '.' .joint) :: .leaf middle (.punct '.' .joint) ::
      .leaf right (.punct '=' spacing) :: rest =>
    some (⟨.dotDotEq, left, right, spacing, some middle⟩, rest)
  | .leaf left (.punct '.' .joint) :: .leaf right (.punct '.' spacing) :: rest =>
    some (⟨.dotDot, left, right, spacing, none⟩, rest)
  | _ => none

end Silmaril.Languages.Rust
