module

public import Silmaril.Languages.Rust.Attribute.Defs
public import Silmaril.Languages.Rust.Grammar.MacroInvocation
public import Silmaril.Languages.Rust.Syntax.Defs

/-! # Source syntax for the general item fragment -/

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
  deriving DecidableEq, Repr

/-- Prefix shared by items, enum variants, and fields. Attributes are in source order. -/
structure ItemDecoration where
  outerAttrs : List Attribute
  visibility : Option Visibility
  deriving Repr

/-- A declaration with its written prefix. The declaration's own span excludes the prefix. -/
structure Decorated (α : Type) where
  decoration : ItemDecoration
  value : α
  deriving Repr

/-- A named field from its identifier through its type. The following comma,
including a trailing comma before the closing brace, is recorded separately. -/
structure StructField where
  span : Span
  name : Ident
  colonSpan : Span
  ty : Ty
  commaSpan : Option Span
  deriving Repr

/-- The two admitted struct forms. Braces are retained even for an empty field list. -/
inductive StructBody where
  | named (openSpan closeSpan : Span) (fields : List (Decorated StructField))
  | unit (semiSpan : Span)
  deriving Repr

/-- A struct declaration, from `struct` through its closing brace or semicolon. -/
structure StructItem where
  span : Span
  keywordSpan : Span
  name : Ident
  body : StructBody
  deriving Repr

/-- An unnamed field. The span covers its type and the following comma is separate. -/
structure TupleField where
  span : Span
  ty : Ty
  commaSpan : Option Span
  deriving Repr

/-- Parentheses and braces distinguish empty tuple and named variants from a unit variant. -/
inductive EnumVariantBody where
  | unit
  | tuple (openSpan closeSpan : Span) (fields : List (Decorated TupleField))
  | named (openSpan closeSpan : Span) (fields : List (Decorated StructField))
  deriving Repr

/-- A variant from its identifier through its body, with its following comma separate. -/
structure EnumVariant where
  span : Span
  name : Ident
  body : EnumVariantBody
  commaSpan : Option Span
  deriving Repr

/-- An enum declaration from `enum` through its closing brace. -/
structure EnumItem where
  span : Span
  keywordSpan : Span
  name : Ident
  openSpan : Span
  closeSpan : Span
  variants : List (Decorated EnumVariant)
  deriving Repr

/-- The written rename target, including the anonymous `_` target. -/
inductive UseAliasTarget where
  | ident (name : Ident)
  | underscore (span : Span)
  deriving Repr

structure UseAlias where
  asSpan : Span
  target : UseAliasTarget
  deriving Repr

/-- A simple use declaration, from `use` through the semicolon. -/
structure UseItem where
  span : Span
  keywordSpan : Span
  path : SimplePath
  alias : Option UseAlias
  semiSpan : Span
  deriving Repr

/-- An out-of-line declaration records only its semicolon. An inline body
holds its own leading inner attributes and ordered decorated items. -/
inductive ModuleBody (α : Type) where
  | declaration (semiSpan : Span)
  | inline (openSpan closeSpan : Span) (innerAttrs : List Attribute)
      (items : List (Decorated α))

/-- A module from `mod` through the semicolon or closing brace. -/
structure ModuleItem (α : Type) where
  span : Span
  keywordSpan : Span
  name : Ident
  body : ModuleBody α

/-- A bare invocation with its item terminator. Parentheses and brackets require
a semicolon. With braces the closing delimiter ends the item. -/
structure MacroItem where
  invocation : MacroInvocation
  semiSpan : Option Span
  deriving Repr

/-- From the start of the path through the closing delimiter or semicolon. -/
def MacroItem.span (item : MacroItem) : Span :=
  ⟨item.invocation.span.startByte, item.semiSpan.elim item.invocation.span.endByte Span.endByte⟩

/-- Items admitted at file scope and inside inline modules. -/
inductive Item where
  | fnItem (item : FnItem)
  | structItem (item : StructItem)
  | useItem (item : UseItem)
  | enumItem (item : EnumItem)
  | modItem (item : ModuleItem Item)
  | macroItem (item : MacroItem)

def Item.span : Item → Span
  | .fnItem item => item.span
  | .structItem item => item.span
  | .useItem item => item.span
  | .enumItem item => item.span
  | .modItem item => item.span
  | .macroItem item => item.span

/-- A complete source file. Its span includes trivia. Inner attributes precede
every item and all lists retain source order. -/
structure ItemFile where
  span : Span
  innerAttrs : List Attribute
  items : List (Decorated Item)

end Silmaril.Languages.Rust
