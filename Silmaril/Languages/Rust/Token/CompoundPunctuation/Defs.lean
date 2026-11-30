module

public import Silmaril.Languages.Rust.Token.Defs

/-! # Selected two-leaf punctuation over grouped Rust source tokens -/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- Supported compound punctuation spellings. -/
inductive CompoundPunctuationKind where
  | fatArrow
  | starEq
  | plusEq
  deriving DecidableEq, Repr

def CompoundPunctuationKind.spelling : CompoundPunctuationKind → String
  | .fatArrow => "=>"
  | .starEq => "*="
  | .plusEq => "+="

/-- The first leaf is joint. The second leaf's spacing describes its
original relation to the next raw lexeme. -/
structure CompoundPunctuation where
  kind : CompoundPunctuationKind
  leftSpan : Span
  rightSpan : Span
  rightSpacing : Spacing
  deriving DecidableEq, Repr

/-- From the start of the first leaf to the end of the second leaf. -/
def CompoundPunctuation.span (punctuation : CompoundPunctuation) : Span :=
  ⟨punctuation.leftSpan.startByte, punctuation.rightSpan.endByte⟩

/-- The written prefix for each supported compound, preserving both leaf
spans, the second leaf's spacing, and the original suffix. -/
inductive CompoundPunctuationPrefix :
    List TokenTree → CompoundPunctuation → List TokenTree → Prop where
  | fatArrow {left right : Span} {spacing : Spacing} {rest : List TokenTree} :
      CompoundPunctuationPrefix (.leaf left (.punct '=' .joint) :: .leaf right (.punct '>' spacing) :: rest)
        ⟨.fatArrow, left, right, spacing⟩ rest
  | starEq {left right : Span} {spacing : Spacing} {rest : List TokenTree} :
      CompoundPunctuationPrefix (.leaf left (.punct '*' .joint) :: .leaf right (.punct '=' spacing) :: rest)
        ⟨.starEq, left, right, spacing⟩ rest
  | plusEq {left right : Span} {spacing : Spacing} {rest : List TokenTree} :
      CompoundPunctuationPrefix (.leaf left (.punct '+' .joint) :: .leaf right (.punct '=' spacing) :: rest)
        ⟨.plusEq, left, right, spacing⟩ rest

/-- Recognize one supported compound at a sibling boundary. This bounded
lookup has three distinct left glyphs and inspects at most two leaves.
A joint second leaf can still precede an untouched sibling. -/
def parseCompoundPunctuationPrefix :
    List TokenTree → Option (CompoundPunctuation × List TokenTree)
  | .leaf left (.punct '=' .joint) :: .leaf right (.punct '>' spacing) :: rest =>
    some (⟨.fatArrow, left, right, spacing⟩, rest)
  | .leaf left (.punct '*' .joint) :: .leaf right (.punct '=' spacing) :: rest =>
    some (⟨.starEq, left, right, spacing⟩, rest)
  | .leaf left (.punct '+' .joint) :: .leaf right (.punct '=' spacing) :: rest =>
    some (⟨.plusEq, left, right, spacing⟩, rest)
  | _ => none

end Silmaril.Languages.Rust
