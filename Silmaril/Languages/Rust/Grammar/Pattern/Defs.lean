module

public import Silmaril.Languages.Rust.Grammar.FnTypeParams
public import Silmaril.Languages.Rust.Grammar.SimplePath.Defs

/-!
# Grouped Rust pattern prefixes

The input consists of grouped word, punctuation and delimiter tokens. The
rules preserve the original word spelling and byte ranges. Names are unresolved.
The fragment covers wildcards, bare names, mutable names and tuple-struct
patterns with single-identifier heads. Name resolution, refutability and
diagnostic correspondence are outside this contract.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- Pattern names and bare type parameters use the same source identifier rules. -/
abbrev PatternIdent := FnTypeParamIdent

/-- A continuation belonging to a path syntax outside this fragment. -/
inductive PatternPathStart : List TokenTree → Prop where
  | angle {span : Span} {spacing : Spacing} {rest : List TokenTree} :
      PatternPathStart (.leaf span (.punct '<' spacing) :: rest)
  | separator {trees rest : List TokenTree} {span : Span} :
      SimplePathSeparator trees span rest → PatternPathStart trees

/-- Parenthesized field syntax commits a plain name to a tuple-struct pattern. -/
inductive PatternFieldsStart : List TokenTree → Prop where
  | paren {openSpan closeSpan : Span} {inside rest : List TokenTree} :
      PatternFieldsStart (.group .paren openSpan closeSpan inside :: rest)

mutual

/-- One pattern from the front of grouped siblings, with its exact suffix. -/
inductive PatternPrefix : List TokenTree → Pattern → List TokenTree → Prop where
  | wildcard {span : Span} {rest : List TokenTree} :
      PatternPrefix (.leaf span (.word "_") :: rest) (.wildcard span) rest
  | ident {span : Span} {spelling : String} {name : Ident} {rest : List TokenTree} :
      PatternIdent span spelling name → ¬ PatternPathStart rest → ¬ PatternFieldsStart rest →
      PatternPrefix (.leaf span (.word spelling) :: rest) (.ident name) rest
  | mutIdent {mutSpan nameSpan : Span} {spelling : String} {name : Ident} {rest : List TokenTree} :
      PatternIdent nameSpan spelling name → ¬ PatternPathStart rest →
      PatternPrefix (.leaf mutSpan (.word "mut") :: .leaf nameSpan (.word spelling) :: rest)
        (.mutIdent mutSpan name) rest
  | tupleStruct {headSpan openSpan closeSpan : Span} {spelling : String} {head : Ident}
      {inside rest : List TokenTree} {fields : List (Pattern × Option Span)} :
      PatternIdent headSpan spelling head → PatternFields inside fields →
      PatternPrefix
        (.leaf headSpan (.word spelling) :: .group .paren openSpan closeSpan inside :: rest)
        (.tupleStruct head openSpan (fields.map Prod.fst) (fields.filterMap Prod.snd) closeSpan) rest

/-- A complete list of fields in one parenthesis group. A comma followed by
the empty list is the trailing-comma case. -/
inductive PatternFields : List TokenTree → List (Pattern × Option Span) → Prop where
  | empty : PatternFields [] []
  | last {trees : List TokenTree} {field : Pattern} :
      PatternPrefix trees field [] → PatternFields trees [(field, none)]
  | comma {trees rest : List TokenTree} {field : Pattern} {span : Span} {spacing : Spacing}
      {fields : List (Pattern × Option Span)} :
      PatternPrefix trees field (.leaf span (.punct ',' spacing) :: rest) →
      PatternFields rest fields → PatternFields trees ((field, some span) :: fields)

end

/-- The portion of a `for` header after its keyword, leaving the iterator and
body siblings untouched. The label and keyword precede this seam. -/
inductive ForPatternHead : List TokenTree → Pattern → Span → List TokenTree → Prop where
  | head {trees rest : List TokenTree} {pattern : Pattern} {inSpan : Span} :
      PatternPrefix trees pattern (.leaf inSpan (.word "in") :: rest) →
      ForPatternHead trees pattern inSpan rest

mutual

/-- A sufficient fuel bound computed from the pattern alone. It charges each
pattern and field and leaves room to inspect the end of each field list. -/
def patternWeight : Pattern → Nat
  | .wildcard .. | .ident .. | .mutIdent .. => 1
  | .tupleStruct _ _ fields _ _ => patternListWeight fields + 2

/-- The total weight of the fields, including one unit per list element. -/
def patternListWeight : List Pattern → Nat
  | [] => 0
  | field :: fields => patternWeight field + patternListWeight fields + 1

end

end Silmaril.Languages.Rust.Grammar
