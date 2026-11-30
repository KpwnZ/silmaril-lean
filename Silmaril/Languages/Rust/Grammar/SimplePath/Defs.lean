module

public import Silmaril.Languages.Rust.Grammar.SimplePath
public import Silmaril.Languages.Rust.Grammar.Rules

/-! # Simple paths in grouped Rust source

The [Rust 1.85.0 Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/paths.md#simple-paths)
gives `SimplePath` an optional leading `::`, a segment, and any number of
`::`–segment pairs. The source fragment covers identifiers and the path keywords
`super`, `self`, and `crate`. The lexer supplies identifier character validity.
Macro-generated `$crate`, path resolution, and caller-selected terminals
such as those used by glob imports are outside this contract.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- The admissible spellings of an already grouped source word in a simple path. -/
inductive SimplePathWord : String → Prop where
  | keyword {spelling : String} (member : spelling ∈ ["crate", "self", "super"]) :
      SimplePathWord spelling
  | plain {spelling : String} (plainWord : rawIdentText spelling = none)
      (nonempty : spelling ≠ "") (nonWildcard : spelling ≠ "_")
      (unreserved : isRust2024Reserved spelling = false) : SimplePathWord spelling
  | raw {spelling name : String} (rawWord : rawIdentText spelling = some name)
      (nonempty : name ≠ "") (nonWildcard : name ≠ "_")
      (allowed : isForbiddenRawIdent name = false) : SimplePathWord spelling

/-- Two adjacent colon punctuation leaves form a separator when the first is joint. -/
inductive SimplePathSeparator : List TokenTree → Span → List TokenTree → Prop where
  | colons {left right : Span} {spacing : Spacing} {rest : List TokenTree} :
      SimplePathSeparator
        (.leaf left (.punct ':' .joint) :: .leaf right (.punct ':' spacing) :: rest)
        ⟨left.startByte, right.endByte⟩ rest

/-- A path starts with a separator whenever its first two siblings form one. -/
inductive SimplePathRoot : List TokenTree → Option Span → List TokenTree → Prop where
  | omitted {trees : List TokenTree}
      (noSeparator : ¬ ∃ span rest, SimplePathSeparator trees span rest) :
      SimplePathRoot trees none trees
  | rooted {trees rest : List TokenTree} {span : Span}
      (separator : SimplePathSeparator trees span rest) : SimplePathRoot trees (some span) rest

/-- Each tail step consumes a separator and a segment. A tail can stop only
where there is no separator, so even a dangling joint `::` commits to a step. -/
inductive SimplePathTail : List TokenTree → List SimplePathStep → List TokenTree → Prop where
  | stop {trees : List TokenTree}
      (noSeparator : ¬ ∃ span rest, SimplePathSeparator trees span rest) :
      SimplePathTail trees [] trees
  | step {trees afterSegment rest : List TokenTree} {separatorSpan segmentSpan : Span}
      {spelling : String} {steps : List SimplePathStep}
      (separator : SimplePathSeparator trees separatorSpan
        (.leaf segmentSpan (.word spelling) :: afterSegment))
      (segment : SimplePathWord spelling) (tail : SimplePathTail afterSegment steps rest) :
      SimplePathTail trees (⟨separatorSpan, ⟨segmentSpan, spelling⟩⟩ :: steps) rest

/-- A maximal simple path prefix, carrying its exact AST and original sibling remainder. -/
inductive SimplePathPrefix : List TokenTree → SimplePath → List TokenTree → Prop where
  | path {trees afterHead rest : List TokenTree} {leading : Option Span} {headSpan : Span}
      {spelling : String} {steps : List SimplePathStep}
      (root : SimplePathRoot trees leading (.leaf headSpan (.word spelling) :: afterHead))
      (head : SimplePathWord spelling) (tail : SimplePathTail afterHead steps rest) :
      SimplePathPrefix trees
        ⟨⟨leading.elim headSpan.startByte Span.startByte,
          steps.getLast?.elim headSpan.endByte (fun step => step.segment.span.endByte)⟩,
          leading, ⟨headSpan, spelling⟩, steps⟩ rest

end Silmaril.Languages.Rust.Grammar
