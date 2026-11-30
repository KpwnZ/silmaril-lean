module

public import Silmaril.Languages.Rust.Token.CompoundPunctuation.Defs
import Silmaril.Proofs.Languages.Rust.Token.CompoundPunctuation

namespace Silmaril.Languages.Rust

/-- Successful recognition corresponds exactly to a written compound prefix,
with its kind, original leaf spans, and untouched sibling suffix. -/
public theorem parseCompoundPunctuationPrefix_iff {trees rest : List TokenTree}
    {punctuation : CompoundPunctuation} :
    parseCompoundPunctuationPrefix trees = some (punctuation, rest) ↔
      CompoundPunctuationPrefix trees punctuation rest :=
  Silmaril.Proofs.Languages.Rust.parseCompoundPunctuationPrefix_iff

/-- Failure excludes every declarative compound prefix in the family. -/
public theorem parseCompoundPunctuationPrefix_eq_none_iff {trees : List TokenTree} :
    parseCompoundPunctuationPrefix trees = none ↔
      ¬ ∃ punctuation rest, CompoundPunctuationPrefix trees punctuation rest :=
  Silmaril.Proofs.Languages.Rust.parseCompoundPunctuationPrefix_eq_none_iff

/-- A written prefix consumes exactly the number of leaves of its kind. -/
public theorem compoundPunctuationPrefix_width {trees rest : List TokenTree}
    {punctuation : CompoundPunctuation} (h : CompoundPunctuationPrefix trees punctuation rest) :
    trees.length = rest.length + punctuation.kind.width :=
  Silmaril.Proofs.Languages.Rust.compoundPunctuationPrefix_width h

end Silmaril.Languages.Rust
