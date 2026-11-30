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

/-- Failure excludes all three declarative compound prefixes. -/
public theorem parseCompoundPunctuationPrefix_eq_none_iff {trees : List TokenTree} :
    parseCompoundPunctuationPrefix trees = none ↔
      ¬ ∃ punctuation rest, CompoundPunctuationPrefix trees punctuation rest :=
  Silmaril.Proofs.Languages.Rust.parseCompoundPunctuationPrefix_eq_none_iff

end Silmaril.Languages.Rust
