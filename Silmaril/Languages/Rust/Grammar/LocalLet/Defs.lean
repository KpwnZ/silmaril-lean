module

public import Silmaril.Languages.Rust.Grammar.Pattern.Defs
public import Silmaril.Languages.Rust.Grammar.Parser

/-!
# Initialized local let prefixes

This statement grammar covers one initialized local `let` through its written
semicolon. It uses the independent grouped pattern relation. The type and
initializer portions are parameters. Their production instantiation uses the
existing type and expression prefix parsers with the caller's fuel and EOF byte.
The rules do not specify how these delegates parse or how the rest of a block parses.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- One annotation colon, excluding a joint `::`. -/
inductive LetColon : List TokenTree → Span → List TokenTree → Prop where
  | colon {span : Span} {spacing : Spacing} {rest : List TokenTree} :
      (¬ ∃ combined suffix, SimplePathSeparator (.leaf span (.punct ':' spacing) :: rest)
        combined suffix) →
      LetColon (.leaf span (.punct ':' spacing) :: rest) span rest

/-- Punctuation that joins with an adjacent equals sign. -/
inductive LetFusedEquals : List TokenTree → Prop where
  | eqEq {left right : Span} {spacing : Spacing} {rest : List TokenTree} :
      LetFusedEquals (.leaf left (.punct '=' .joint) :: .leaf right (.punct '=' spacing) :: rest)
  | arrow {left right : Span} {spacing : Spacing} {rest : List TokenTree} :
      LetFusedEquals (.leaf left (.punct '=' .joint) :: .leaf right (.punct '>' spacing) :: rest)

/-- A standalone initializer equals sign. -/
inductive LetEquals : List TokenTree → Span → List TokenTree → Prop where
  | equals {span : Span} {spacing : Spacing} {rest : List TokenTree} :
      (¬ LetFusedEquals (.leaf span (.punct '=' spacing) :: rest)) →
      LetEquals (.leaf span (.punct '=' spacing) :: rest) span rest

/-- Conversion of the two named patterns to the existing binder carrier. -/
inductive NamedLetPattern : Pattern → Binder → Prop where
  | ident (name : Ident) : NamedLetPattern (.ident name) ⟨name.span, name, .immutable⟩
  | mutIdent (mutSpan : Span) (name : Ident) :
      NamedLetPattern (.mutIdent mutSpan name)
        ⟨⟨mutSpan.startByte, name.span.endByte⟩, name, .mutable⟩

/-- An optional annotation, with the type grammar supplied by the caller. -/
inductive LetAnnotation (TypePrefix : List TokenTree → Ty → List TokenTree → Nat → Prop)
    (eofByte : Nat) : List TokenTree → Option Ty → List TokenTree → Nat → Prop where
  | omitted {trees : List TokenTree} :
      (¬ ∃ span rest, LetColon trees span rest) →
      LetAnnotation TypePrefix eofByte trees none trees eofByte
  | written {trees typeInput rest : List TokenTree} {span : Span} {ty : Ty} {endByte : Nat} :
      LetColon trees span typeInput → TypePrefix typeInput ty rest endByte →
      LetAnnotation TypePrefix eofByte trees (some ty) rest endByte

/-- The statement carrier determined by its pattern and written annotation. -/
inductive InitializedLetAST (letSpan equalsSpan semiSpan : Span) (init : Expr) :
    Pattern → Option Ty → Stmt → Prop where
  | named {pattern : Pattern} {binder : Binder} {annotation : Option Ty} :
      NamedLetPattern pattern binder →
      InitializedLetAST letSpan equalsSpan semiSpan init pattern annotation
        (.letBind ⟨letSpan.startByte, semiSpan.endByte⟩ binder annotation init)
  | wildcard {span : Span} :
      InitializedLetAST letSpan equalsSpan semiSpan init (.wildcard span) none
        (.letPattern ⟨letSpan.startByte, semiSpan.endByte⟩ letSpan (.wildcard span) equalsSpan init semiSpan)
  | tupleStruct {head : Ident} {openSpan closeSpan : Span} {fields : List Pattern}
      {commas : List Span} :
      InitializedLetAST letSpan equalsSpan semiSpan init (.tupleStruct head openSpan fields commas closeSpan) none
        (.letPattern ⟨letSpan.startByte, semiSpan.endByte⟩ letSpan
          (.tupleStruct head openSpan fields commas closeSpan) equalsSpan init semiSpan)

/-- The exact statement and unchanged sibling suffix of an initialized local
let. The pattern remains available in the derivation even for the legacy AST. -/
inductive InitializedLetPrefix (TypePrefix : List TokenTree → Ty → List TokenTree → Nat → Prop)
    (InitPrefix : Nat → List TokenTree → Expr → List TokenTree → Prop) (eofByte : Nat) :
    List TokenTree → Pattern → Stmt → List TokenTree → Prop where
  | statement {patternInput afterPattern afterAnnotation initInput rest : List TokenTree}
      {letSpan equalsSpan semiSpan : Span} {semiSpacing : Spacing}
      {pattern : Pattern} {annotation : Option Ty} {init : Expr} {stmt : Stmt} {initEof : Nat} :
      PatternPrefix patternInput pattern afterPattern →
      LetAnnotation TypePrefix eofByte afterPattern annotation afterAnnotation initEof →
      LetEquals afterAnnotation equalsSpan initInput →
      InitPrefix initEof initInput init (.leaf semiSpan (.punct ';' semiSpacing) :: rest) →
      InitializedLetAST letSpan equalsSpan semiSpan init pattern annotation stmt →
      InitializedLetPrefix TypePrefix InitPrefix eofByte (.leaf letSpan (.word "let") :: patternInput)
        pattern stmt rest

/-- Instantiation with precisely the production delegates and remaining fuel
at the initialized-let seam. -/
abbrev ProductionInitializedLet (fuel eofByte : Nat) :=
  InitializedLetPrefix
    (fun input ty rest endByte => Parser.localLetTypePrefix fuel eofByte input = .ok (ty, rest, endByte))
    (fun initEof input expr rest => Parser.localLetInitPrefix fuel initEof input = .ok (expr, rest))
    eofByte

end Silmaril.Languages.Rust.Grammar
