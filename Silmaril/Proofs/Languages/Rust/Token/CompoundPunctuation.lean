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
    · cases h
      exact .dotDotDot
    · cases h
      exact .dotDotEq
    · cases h
      rename_i noDot noEquals
      apply CompoundPunctuationPrefix.dotDot
      intro continuation
      cases continuation with
      | dot => exact noDot _ _ _ rfl rfl
      | equals => exact noEquals _ _ _ rfl rfl
    · contradiction
  · intro h
    cases h with
    | @dotDot left right spacing rest boundary =>
      cases spacing with
      | alone => rfl
      | joint =>
        cases rest with
        | nil => rfl
        | cons tree suffix =>
          cases tree with
          | group => rfl
          | leaf span leaf =>
            cases leaf with
            | punct c finalSpacing =>
              by_cases dot : c = '.'
              · subst c
                exact (boundary .dot).elim
              by_cases equals : c = '='
              · subst c
                exact (boundary .equals).elim
              simp [parseCompoundPunctuationPrefix, dot, equals]
            | _ => rfl
    | _ => rfl

public theorem compoundPunctuationPrefix_width {trees rest : List TokenTree}
    {punctuation : CompoundPunctuation} (h : CompoundPunctuationPrefix trees punctuation rest) :
    trees.length = rest.length + punctuation.kind.width := by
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
