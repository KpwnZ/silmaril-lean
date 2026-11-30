module

public import Silmaril.Languages.Rust.Grammar.MacroInvocation
public import Silmaril.Languages.Rust.Grammar.SimplePath.Defs

/-! # Bare macro invocation prefixes

The [Rust 1.85.0 Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/macros.md#macro-invocation)
defines `MacroInvocation` as `SimplePath ! DelimTokenTree`. Grouped source
represents each of the three delimiter forms by a single group. Its delimiter,
spans and child trees are carried verbatim, including any doc-comment projection
already performed by grouping. The relation starts after lexing and grouping.

The caller handles item or statement terminators and whole-input consumption.
Matcher validation, expansion, hygiene, and resolution are outside this grammar.
-/

namespace Silmaril.Languages.Rust.Grammar

/-- A written simple path followed by a bang and one group. The bang has a
group as its next sibling, which rules out the joint punctuation pair `!=`.
The result carries the exact invocation AST and original siblings after the group. -/
public inductive BareMacroInvocationPrefix :
    List TokenTree → MacroInvocation → List TokenTree → Prop where
  | invocation {trees children rest : List TokenTree} {path : SimplePath}
      {bangSpan openSpan closeSpan : Span} {spacing : Spacing} {delimiter : Delimiter}
      (writtenPath : SimplePathPrefix trees path
        (.leaf bangSpan (.punct '!' spacing) :: .group delimiter openSpan closeSpan children :: rest)) :
      BareMacroInvocationPrefix trees
        ⟨⟨path.span.startByte, closeSpan.endByte⟩, path, bangSpan,
          ⟨delimiter, openSpan, closeSpan, children⟩⟩ rest

end Silmaril.Languages.Rust.Grammar
