module

public import Silmaril.Languages.Rust.Token.Defs

namespace Silmaril.Languages.Rust

/-- Scan raw kinds with the most recent physical opener at the head of the stack.
A close must match and pop that opener. `none` signals an unexpected or mismatched
close, and the final stack records any unclosed openers. All other raw kinds leave
the stack alone, including preamble trivia, doc comments and lifetimes. -/
@[expose] public def scanPhysicalDelimiters : List RawKind → List Delimiter → Option (List Delimiter)
  | [], stack => some stack
  | .openDelim delim :: rest, stack => scanPhysicalDelimiters rest (delim :: stack)
  | .closeDelim _ :: _, [] => none
  | .closeDelim delim :: rest, opener :: stack =>
    if opener = delim then scanPhysicalDelimiters rest stack else none
  | _ :: rest, stack => scanPhysicalDelimiters rest stack

/-- Read a physical literal as a spanned leaf. Legacy decimals map to
`.decimal` leaves and all other literals retain their `LiteralKind`. -/
@[expose] public def Lexeme.literalLeaf? (lexeme : Lexeme) : Option (Span × Leaf) :=
  match lexeme.kind with
  | .decimal => some (lexeme.span, .decimal lexeme.text)
  | .literal kind => some (lexeme.span, .literal kind lexeme.text)
  | _ => none

mutual
  /-- Read the literal leaves of a tree, including strings generated from doc comments. -/
  @[expose] public def TokenTree.literalLeaves : TokenTree → List (Span × Leaf)
    | .leaf span token =>
      match token with
      | .decimal _ | .literal _ _ => [(span, token)]
      | _ => []
    | .group _ _ _ children => literalLeavesIn children
  termination_by structural tree => tree

  /-- Read the literal leaves of a forest in left-to-right order, descending
  into each group at its position. -/
  @[expose] public def TokenTree.literalLeavesIn : List TokenTree → List (Span × Leaf)
    | [] => []
    | tree :: rest => tree.literalLeaves ++ literalLeavesIn rest
  termination_by structural trees => trees
end

end Silmaril.Languages.Rust
