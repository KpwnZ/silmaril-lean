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

/-- A written foreign parameter pattern. Named parameters keep raw spelling
information through `Ident`, and wildcards keep the underscore span. -/
inductive ForeignParamPattern where
  | named (name : Ident)
  | wildcard (underscoreSpan : Span)

def ForeignParamPattern.span : ForeignParamPattern → Span
  | .named name => name.span
  | .wildcard span => span

/-- One foreign parameter, from its pattern through its type. A following
comma is recorded separately, including a trailing comma on the final entry. -/
structure ForeignParam where
  span : Span
  pattern : ForeignParamPattern
  colonSpan : Span
  ty : Ty
  commaSpan : Option Span

/-- An identifier or wildcard and its colon before a terminal `...`. -/
structure ForeignVariadicBinder where
  pattern : ForeignParamPattern
  colonSpan : Span

/-- A terminal variadic marker with its optional binder, individual dot
spans and any trailing comma. A preceding comma belongs to the last fixed
parameter. -/
structure ForeignVariadic where
  firstDot : Span
  secondDot : Span
  thirdDot : Span
  commaSpan : Option Span
  binder : Option ForeignVariadicBinder := none

/-- From the binder, when written, or the first dot through the last dot. -/
def ForeignVariadic.span (marker : ForeignVariadic) : Span :=
  ⟨marker.binder.elim marker.firstDot.startByte (·.pattern.span.startByte), marker.thirdDot.endByte⟩

/-- A nongeneric foreign function signature with written delimiters, optional
return arrow and optional variadic marker. Its semicolon is on `ForeignItem`. -/
structure ForeignFnHeader where
  keywordSpan : Span
  name : Ident
  openParen : Span
  closeParen : Span
  params : List ForeignParam
  returnType : Option (Span × Ty)
  variadic : Option ForeignVariadic := none

/-- The supported declaration heads, with the semicolon stored on `ForeignItem`. -/
inductive ForeignDeclaration where
  | function (header : ForeignFnHeader)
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
`abi = none` records that the ABI was omitted in the source. `innerAttrs`
holds the attributes at the start of the body in source order. -/
structure ExternBlock where
  span : Span
  unsafeSpan : Span
  externSpan : Span
  abi : Option ExternAbi
  openBrace : Span
  closeBrace : Span
  items : List ForeignItem
  innerAttrs : List Attribute := []

end Silmaril.Languages.Rust
