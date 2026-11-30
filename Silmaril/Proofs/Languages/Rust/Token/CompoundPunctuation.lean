module

public import Silmaril.Languages.Rust.Token.CompoundPunctuation.Defs

namespace Silmaril.Proofs.Languages.Rust

open Silmaril.Languages.Rust

public theorem parseCompoundPunctuationPrefix_iff {trees rest : List TokenTree}
    {punctuation : CompoundPunctuation} :
    parseCompoundPunctuationPrefix trees = some (punctuation, rest) ↔
      CompoundPunctuationPrefix trees punctuation rest := by
  constructor
  · intro h
    unfold parseCompoundPunctuationPrefix at h
    split at h
    · cases h
      exact .fatArrow
    · cases h
      exact .starEq
    · cases h
      exact .plusEq
    · contradiction
  · intro h
    cases h <;> rfl

public theorem parseCompoundPunctuationPrefix_eq_none_iff {trees : List TokenTree} :
    parseCompoundPunctuationPrefix trees = none ↔
      ¬ ∃ punctuation rest, CompoundPunctuationPrefix trees punctuation rest := by
  constructor
  · rintro h ⟨punctuation, rest, written⟩
    rw [parseCompoundPunctuationPrefix_iff.mpr written] at h
    contradiction
  · intro missing
    cases h : parseCompoundPunctuationPrefix trees with
    | none => rfl
    | some parsed => exact (missing ⟨parsed.1, parsed.2, parseCompoundPunctuationPrefix_iff.mp h⟩).elim

end Silmaril.Proofs.Languages.Rust
