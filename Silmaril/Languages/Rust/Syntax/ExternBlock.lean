module

public import Silmaril.Languages.Rust.Attribute.Defs
public import Silmaril.Languages.Rust.Syntax.AssociatedFunction.Defs
public import Silmaril.Languages.Rust.Syntax.Visibility.Defs

/-! # Rust 2024 foreign declarations -/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- The exact ABI literal token, including quotes, escapes and any raw delimiters. -/
structure ExternAbi where
  span : Span
  spelling : String

/-- An explicit member qualifier. Omission is represented by `none`. -/
inductive ForeignSafety where
  | safe (keywordSpan : Span)
  | «unsafe» (keywordSpan : Span)

/-- The supported declaration heads, with the semicolon stored on `ForeignItem`. -/
inductive ForeignDeclaration where
  | function (header : AssociatedFnHeader)
  | static (keywordSpan : Span) (mutSpan : Option Span) (name : Ident) (colonSpan : Span) (ty : Ty)

/-- A declaration from its safety qualifier or declaration keyword through its
semicolon. Outer attributes and written visibility carry their own spans. -/
structure ForeignItem where
  span : Span
  outerAttrs : List Attribute
  safety : Option ForeignSafety
  declaration : ForeignDeclaration
  semiSpan : Span
  visibility : Option Visibility := none

/-- A block from `unsafe` through the closing brace, excluding outer decoration.
`abi = none` records that the ABI was omitted in the source. -/
structure ExternBlock where
  span : Span
  unsafeSpan : Span
  externSpan : Span
  abi : Option ExternAbi
  openBrace : Span
  closeBrace : Span
  items : List ForeignItem

end Silmaril.Languages.Rust
