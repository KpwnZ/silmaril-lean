module

public import Silmaril.Languages.Rust.Grammar.Words
public import Silmaril.Languages.Rust.Syntax.ExternBlock.Defs

/-! # Grouped syntax for foreign function lifetime clauses -/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- Profile over a lexer-admitted lifetime name. The placeholder is excluded
in these clauses. Static lifetimes can appear in predicates or bounds. -/
def foreignLifetimeName (binder : Bool) (spelling : String) : Bool :=
  spelling != "" && spelling != "_" && spelling != "r#_" &&
    (spelling == "static" || !isRust2024Reserved spelling) &&
    (!binder || (spelling != "static" && spelling != "r#static"))

/-- Test the next grouped sibling for one of the indicated punctuation leaves. -/
def foreignLifetimeStops (stops : List Char) : List TokenTree → Bool
  | .leaf _ (.punct ch _) :: _ => stops.contains ch
  | _ => false

/-- A joint apostrophe and a single lifetime name word preserve both leaves. -/
inductive ForeignLifetimePrefix (binder : Bool) :
    List TokenTree → ForeignLifetime → List TokenTree → Prop where
  | lifetime {apostrophe name : Span} {spelling : String} {rest : List TokenTree}
      (admitted : foreignLifetimeName binder spelling = true) :
      ForeignLifetimePrefix binder
        (.leaf apostrophe (.punct '\'' .joint) :: .leaf name (.word spelling) :: rest)
        ⟨apostrophe, name, spelling⟩ rest

/-- A separated list ending just before a terminal leaf. The terminal remains
in the suffix. Each comma or plus consumes one structural fuel step. -/
inductive ForeignLifetimeList {α : Type}
    (entry : List TokenTree → α → List TokenTree → Prop) (stops : List Char) (separator : Char) :
    Nat → List TokenTree → List (ForeignLifetimeEntry α) → List TokenTree → Prop where
  | stop {fuel : Nat} {trees : List TokenTree} (atStop : foreignLifetimeStops stops trees = true) :
      ForeignLifetimeList entry stops separator (fuel + 1) trees [] trees
  | last {fuel : Nat} {trees rest : List TokenTree} {value : α}
      (more : foreignLifetimeStops stops trees = false) (head : entry trees value rest)
      (atStop : foreignLifetimeStops stops rest = true)
      (noSeparator : foreignLifetimeStops [separator] rest = false) :
      ForeignLifetimeList entry stops separator (fuel + 1) trees [⟨value, none⟩] rest
  | separated {fuel : Nat} {trees afterSeparator rest : List TokenTree} {value : α}
      {values : List (ForeignLifetimeEntry α)} {span : Span} {spacing : Spacing}
      (more : foreignLifetimeStops stops trees = false)
      (head : entry trees value (.leaf span (.punct separator spacing) :: afterSeparator))
      (tail : ForeignLifetimeList entry stops separator fuel afterSeparator values rest) :
      ForeignLifetimeList entry stops separator (fuel + 1) trees (⟨value, some span⟩ :: values) rest

/-- A written colon and lifetime bounds, leaving the enclosing separator or
closing token in place. Empty bounds and a trailing plus are written forms. -/
inductive ForeignLifetimeBoundsPrefix (stops : List Char) :
    List TokenTree → ForeignLifetimeBounds → List TokenTree → Prop where
  | bounds {colon : Span} {spacing : Spacing} {trees rest : List TokenTree}
      {values : List (ForeignLifetimeEntry ForeignLifetime)}
      (list : ForeignLifetimeList (ForeignLifetimePrefix false) stops '+' (trees.length + 1)
        trees values rest) :
      ForeignLifetimeBoundsPrefix stops (.leaf colon (.punct ':' spacing) :: trees)
        ⟨colon, values⟩ rest

/-- Only the outer attribute prefix in this production is opaque. A permitted
binder follows it, then a written bounds clause if a colon is present. -/
inductive ForeignLifetimeParamPrefix
    (outerAttrs : Nat → List TokenTree → List Attribute → List TokenTree → Prop) (eofByte : Nat) :
    List TokenTree → ForeignLifetimeParam → List TokenTree → Prop where
  | unbounded {trees input rest : List TokenTree} {attrs : List Attribute} {name : ForeignLifetime}
      (decoration : outerAttrs eofByte trees attrs input)
      (binder : ForeignLifetimePrefix true input name rest)
      (noColon : foreignLifetimeStops [':'] rest = false) :
      ForeignLifetimeParamPrefix outerAttrs eofByte trees ⟨attrs, name, none⟩ rest
  | bounded {trees input afterName rest : List TokenTree} {attrs : List Attribute}
      {name : ForeignLifetime} {bounds : ForeignLifetimeBounds}
      (decoration : outerAttrs eofByte trees attrs input)
      (binder : ForeignLifetimePrefix true input name afterName)
      (outlives : ForeignLifetimeBoundsPrefix [',', '>'] afterName bounds rest) :
      ForeignLifetimeParamPrefix outerAttrs eofByte trees ⟨attrs, name, some bounds⟩ rest

/-- An optional angle clause after the function name, including empty angles. -/
inductive ForeignLifetimeParamsPrefix
    (outerAttrs : Nat → List TokenTree → List Attribute → List TokenTree → Prop) (eofByte : Nat) :
    List TokenTree → Option ForeignLifetimeParams → List TokenTree → Prop where
  | omitted {trees : List TokenTree} (noAngle : foreignLifetimeStops ['<'] trees = false) :
      ForeignLifetimeParamsPrefix outerAttrs eofByte trees none trees
  | written {openAngle closeAngle : Span} {openSpacing closeSpacing : Spacing}
      {trees rest : List TokenTree} {values : List (ForeignLifetimeEntry ForeignLifetimeParam)}
      (list : ForeignLifetimeList (ForeignLifetimeParamPrefix outerAttrs eofByte) ['>'] ','
        (trees.length + 1) trees values (.leaf closeAngle (.punct '>' closeSpacing) :: rest)) :
      ForeignLifetimeParamsPrefix outerAttrs eofByte (.leaf openAngle (.punct '<' openSpacing) :: trees)
        (some ⟨openAngle, values, closeAngle⟩) rest

/-- A lifetime on each side of the predicate colon, with zero or more bounds. -/
inductive ForeignLifetimePredicatePrefix :
    List TokenTree → ForeignLifetimePredicate → List TokenTree → Prop where
  | predicate {trees afterName rest : List TokenTree} {name : ForeignLifetime}
      {bounds : ForeignLifetimeBounds}
      (subject : ForeignLifetimePrefix false trees name afterName)
      (outlives : ForeignLifetimeBoundsPrefix [',', ';'] afterName bounds rest) :
      ForeignLifetimePredicatePrefix trees ⟨name, bounds⟩ rest

/-- Commit an unraw `for` or an apostrophe to its own clause form. -/
def foreignUnrankedWhereStart : List TokenTree → Bool
  | .leaf _ (.word "for") :: _ | .leaf _ (.punct '\'' _) :: _ => false
  | _ => true

/-- The common type predicate; its written colon is not part of either delegate. -/
inductive ForeignTypePredicatePrefix
    (ty : List TokenTree → Ty → List TokenTree → Prop)
    (ident : List TokenTree → Ident → List TokenTree → Prop) :
    List TokenTree → ForeignTypePredicate → List TokenTree → Prop where
  | predicate {trees boundInput rest : List TokenTree} {colon : Span} {spacing : Spacing}
      {subject : Ty} {bound : Ident}
      (type : ty trees subject (.leaf colon (.punct ':' spacing) :: boundInput))
      (traitName : ident boundInput bound rest) :
      ForeignTypePredicatePrefix ty ident trees ⟨subject, colon, bound⟩ rest

/-- Lifetime outlives syntax, or the same type predicate with or without
one unadorned higher-ranked lifetime binder. -/
inductive ForeignWherePredicatePrefix
    (ty : List TokenTree → Ty → List TokenTree → Prop)
    (ident : List TokenTree → Ident → List TokenTree → Prop) :
    List TokenTree → ForeignWherePredicate → List TokenTree → Prop where
  | lifetime {trees rest : List TokenTree} {value : ForeignLifetimePredicate}
      (head : ForeignLifetimePredicatePrefix trees value rest) :
      ForeignWherePredicatePrefix ty ident trees (.lifetime value) rest
  | ranked {forSpan openAngle closeAngle : Span} {lt gt : Spacing}
      {trees subjectInput rest : List TokenTree} {binder : ForeignLifetime} {value : ForeignTypePredicate}
      (binding : ForeignLifetimePrefix true trees binder
        (.leaf closeAngle (.punct '>' gt) :: subjectInput))
      (head : ForeignTypePredicatePrefix ty ident subjectInput value rest) :
      ForeignWherePredicatePrefix ty ident
        (.leaf forSpan (.word "for") :: .leaf openAngle (.punct '<' lt) :: trees)
        (.ranked ⟨value, forSpan, openAngle, binder, closeAngle⟩) rest
  | unranked {trees rest : List TokenTree} {value : ForeignTypePredicate}
      (start : foreignUnrankedWhereStart trees = true)
      (head : ForeignTypePredicatePrefix ty ident trees value rest) :
      ForeignWherePredicatePrefix ty ident trees (.unranked value) rest

/-- An optional `where` after parameters and return type. The semicolon is a
terminal of the clause and remains in the suffix. -/
inductive ForeignWherePrefix
    (ty : List TokenTree → Ty → List TokenTree → Prop)
    (ident : List TokenTree → Ident → List TokenTree → Prop) :
    List TokenTree → Option ForeignLifetimeWhere → List TokenTree → Prop where
  | omitted {trees : List TokenTree}
      (noWhere : ∀ span rest, trees ≠ .leaf span (.word "where") :: rest) :
      ForeignWherePrefix ty ident trees none trees
  | written {whereSpan semi : Span} {spacing : Spacing} {trees rest : List TokenTree}
      {values : List (ForeignLifetimeEntry ForeignWherePredicate)}
      (list : ForeignLifetimeList (ForeignWherePredicatePrefix ty ident) [';'] ','
        (trees.length + 1) trees values (.leaf semi (.punct ';' spacing) :: rest)) :
      ForeignWherePrefix ty ident (.leaf whereSpan (.word "where") :: trees)
        (some ⟨whereSpan, values⟩) (.leaf semi (.punct ';' spacing) :: rest)

end Silmaril.Languages.Rust.Grammar
