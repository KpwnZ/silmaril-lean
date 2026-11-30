module

public import Silmaril.Languages.Rust.Syntax.Defs
public import Silmaril.Languages.Rust.Token.Defs

/-! # Rust 2024 generic declarations and bounds -/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- The shared type or path AST and its original grouped spelling. The trees
retain punctuation even where the shared AST summarizes it, as in
single-identifier type paths. -/
structure GenericSpelling (α : Type) where
  ast : α
  trees : List TokenTree
  deriving Repr

/-- An element with the separator immediately after it, including a trailing
separator on the last element when written. -/
structure GenericListEntry (α : Type) where
  value : α
  separator : Option Span
  deriving Repr

/-- A written colon and its possibly empty bounds. Entry separators are `+`. -/
structure BoundsClause (α : Type) where
  span : Span
  colon : Span
  bounds : List (GenericListEntry α)
  deriving Repr

/-- An unresolved trait path, including any written `?` and parentheses. -/
structure TraitBound where
  span : Span
  parens : Option (Span × Span)
  question : Option Span
  path : GenericSpelling (SourcePath Ty)
  deriving Repr

/-- A type's bound is a lifetime or a trait path. The modifier `?` belongs only
to the latter. -/
inductive GenericBound where
  | lifetime (name : Lifetime)
  | trait (bound : TraitBound)
  deriving Repr

def GenericBound.span : GenericBound → Span
  | .lifetime name => name.span
  | .trait bound => bound.span

/-- An unresolved parameter declaration. Type and lifetime bounds record
whether a colon was written. A const parameter has a mandatory type. -/
inductive GenericParam where
  | lifetime (span : Span) (name : Lifetime) (bounds : Option (BoundsClause Lifetime))
  | type (span : Span) (name : Ident) (bounds : Option (BoundsClause GenericBound))
  | const (span constSpan : Span) (name : Ident) (colon : Span) (ty : GenericSpelling Ty)
  deriving Repr

def GenericParam.span : GenericParam → Span
  | .lifetime span .. | .type span .. | .const span .. => span

/-- The written angle clause. Entry separators are commas. -/
structure GenericParams where
  span : Span
  openAngle : Span
  params : List (GenericListEntry GenericParam)
  closeAngle : Span
  deriving Repr

/-- A lifetime predicate has only lifetime bounds. A type predicate admits
both lifetime and trait bounds. -/
inductive WherePredicate where
  | lifetime (span : Span) (name : Lifetime) (bounds : BoundsClause Lifetime)
  | type (span : Span) (ty : GenericSpelling Ty) (bounds : BoundsClause GenericBound)
  deriving Repr

def WherePredicate.span : WherePredicate → Span
  | .lifetime span .. | .type span .. => span

/-- A written `where` clause. Entry separators are commas. -/
structure WhereClause where
  span : Span
  whereSpan : Span
  predicates : List (GenericListEntry WherePredicate)
  deriving Repr

end Silmaril.Languages.Rust
