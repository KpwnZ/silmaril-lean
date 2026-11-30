module

public import Silmaril.Languages.Rust.Grammar.SimplePath

/-! # Written Rust 2024 item visibility -/

open Silmaril.Languages.Rust in
deriving instance DecidableEq for SimplePathSegment, SimplePathStep, SimplePath

@[expose] public section

namespace Silmaril.Languages.Rust

/-- The three keywords in shorthand visibility restrictions. -/
inductive VisibilityScope where
  | crate
  | self
  | super
  deriving DecidableEq, Repr

/-- Written visibility. Its absence is represented by `none` in the decoration. -/
inductive Visibility where
  | pub (pubSpan : Span)
  | restricted (pubSpan openSpan : Span) (scope : VisibilityScope) (scopeSpan closeSpan : Span)
  | restrictedIn (pubSpan openSpan inSpan : Span) (path : SimplePath) (closeSpan : Span)
  deriving DecidableEq, Repr

end Silmaril.Languages.Rust
