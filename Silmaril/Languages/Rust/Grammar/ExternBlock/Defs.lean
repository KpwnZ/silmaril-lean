module

public import Silmaril.Languages.Rust.Grammar.ExternBlock
public import Silmaril.Languages.Rust.Grammar.SimplePath.Defs
public import Silmaril.Languages.Rust.Grammar.Visibility.Defs
import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Languages.Rust.Grammar.Parser

/-! # Rust 2024 extern blocks in grouped source

The [pinned Rust Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/external-blocks.md)
describes external blocks and their declarations. These rules describe the
production parser's fragment, starting with grouped siblings. The lexer
supplies literal validity and the distinction between raw and unraw words.
-/

namespace Silmaril.Languages.Rust.Grammar

/-- Zero or one ABI token, retaining its exact spelling and span. For a lexed
string, the closing quote (or final raw delimiter hash) rules out a suffix. -/
public inductive ExternAbiTokens : List TokenTree → Option ExternAbi → Prop where
  | omitted : ExternAbiTokens [] none
  | ordinary {span : Span} {spelling : String} (quote : spelling.back = '"') :
      ExternAbiTokens [.leaf span (.literal .string spelling)] (some ⟨span, spelling⟩)
  | raw {span : Span} {spelling : String} (ending : spelling.back = '"' ∨ spelling.back = '#') :
      ExternAbiTokens [.leaf span (.literal .rawString spelling)] (some ⟨span, spelling⟩)

/-- The shared productions used within a foreign member. Each relation carries
the child EOF, exact result and remaining siblings. The associated-function
production supplies its terminator or body along with its header. -/
public structure ForeignMemberGrammar where
  outerAttrs : Nat → List TokenTree → List Attribute → List TokenTree → Prop
  associatedFn : Nat → List TokenTree → AssociatedFn → List TokenTree → Prop
  ident : Nat → List TokenTree → Ident → List TokenTree → Prop
  ty : Nat → List TokenTree → Ty → List TokenTree → Prop

/-- Interpret the shared productions through their current parsers. Their
internal syntax, budgets and successful consumption are opaque to this grammar. -/
public def productionForeignMemberGrammar : ForeignMemberGrammar where
  outerAttrs eof trees attrs rest := ItemSequence.parseOuterAttrs eof trees = .ok (attrs, rest)
  associatedFn eof trees fn rest := Parser.associatedFunctionPrefix eof true trees = .ok (fn, rest)
  ident eof trees name rest := Parser.identPrefix eof trees = .ok (name, rest)
  ty eof trees ty rest := Parser.typePrefix eof trees = .ok (ty, rest)

/-- A member may spell one unraw safety qualifier. The declaration starts
with an unraw `fn` or `static`, so omission cannot skip a qualifier. -/
public inductive ForeignSafetyTokens : List TokenTree → Option ForeignSafety → Prop where
  | omitted : ForeignSafetyTokens [] none
  | safe {span : Span} : ForeignSafetyTokens [.leaf span (.word "safe")] (some (.safe span))
  | «unsafe» {span : Span} :
      ForeignSafetyTokens [.leaf span (.word "unsafe")] (some (.«unsafe» span))

/-- The optional, unraw `mut` before a foreign static's name. -/
public inductive ForeignStaticMutPrefix : List TokenTree → Option Span → List TokenTree → Prop where
  | omitted {trees : List TokenTree}
      (noMut : ¬ ∃ span rest, trees = .leaf span (.word "mut") :: rest) :
      ForeignStaticMutPrefix trees none trees
  | written {span : Span} {rest : List TokenTree} :
      ForeignStaticMutPrefix (.leaf span (.word "mut") :: rest) (some span) rest

/-- An unraw declaration keyword, followed by the function or static syntax.
Functions require a declaration body and immutable parameter binders. Statics
have a single colon (a joint `::` is excluded) and a semicolon after the type. -/
public inductive ForeignDeclarationPrefix (shared : ForeignMemberGrammar) (eofByte : Nat) :
    List TokenTree → ForeignDeclaration → Span → List TokenTree → Prop where
  | function {keywordSpan semi : Span} {trees rest : List TokenTree} {fn : AssociatedFn}
      (parsed : shared.associatedFn eofByte (.leaf keywordSpan (.word "fn") :: trees) fn rest)
      (body : fn.body = .declaration semi)
      (immutable : ∀ param ∈ fn.header.params, param.binder.mutability ≠ .mutable) :
      ForeignDeclarationPrefix shared eofByte (.leaf keywordSpan (.word "fn") :: trees)
        (.function fn.header) semi rest
  | static {keywordSpan colon semi : Span} {mutSpan : Option Span}
      {trees nameInput typeInput rest : List TokenTree} {name : Ident} {ty : Ty}
      {colonSpacing semiSpacing : Spacing}
      (mutability : ForeignStaticMutPrefix trees mutSpan nameInput)
      (identifier : shared.ident eofByte nameInput name (.leaf colon (.punct ':' colonSpacing) :: typeInput))
      (singleColon : ¬ ∃ span suffix,
        SimplePathSeparator (.leaf colon (.punct ':' colonSpacing) :: typeInput) span suffix)
      (type : shared.ty eofByte typeInput ty (.leaf semi (.punct ';' semiSpacing) :: rest)) :
      ForeignDeclarationPrefix shared eofByte (.leaf keywordSpan (.word "static") :: trees)
        (.static keywordSpan mutSpan name colon ty) semi rest

/-- A member with its exact AST and suffix. The shared visibility relation
consumes the optional prefix between the outer attributes and safety qualifier.
The member span starts at the safety qualifier or declaration keyword. -/
public inductive ForeignItemPrefix (shared : ForeignMemberGrammar) (eofByte : Nat) :
    List TokenTree → ForeignItem → List TokenTree → Prop where
  | item {trees afterAttrs qualifier declarationInput rest : List TokenTree} {attrs : List Attribute}
      {visibility : Option Visibility} {safety : Option ForeignSafety}
      {declaration : ForeignDeclaration} {semi : Span}
      (attributes : shared.outerAttrs eofByte trees attrs afterAttrs)
      (visibilitySyntax : VisibilityPrefix afterAttrs visibility (qualifier ++ declarationInput))
      (qualifierSyntax : ForeignSafetyTokens qualifier safety)
      (written : ForeignDeclarationPrefix shared eofByte declarationInput declaration semi rest) :
      ForeignItemPrefix shared eofByte trees
        ⟨⟨(qualifier ++ declarationInput).head?.elim eofByte (·.span.startByte), semi.endByte⟩,
          attrs, safety, declaration, semi, visibility⟩ rest

/-- All brace children are consumed in member order. The bound counts member
steps and is initially the number of child siblings. This includes the actual
loop's success on empty input at budget zero, without a decrease assumption
on the shared productions. -/
public inductive ForeignMembers (shared : ForeignMemberGrammar) (eofByte : Nat) :
    Nat → List TokenTree → List ForeignItem → Prop where
  | nil {budget : Nat} : ForeignMembers shared eofByte budget [] []
  | cons {budget : Nat} {first : TokenTree} {trees rest : List TokenTree}
      {item : ForeignItem} {items : List ForeignItem}
      (head : ForeignItemPrefix shared eofByte (first :: trees) item rest)
      (tail : ForeignMembers shared eofByte budget rest items) :
      ForeignMembers shared eofByte (budget + 1) (first :: trees) (item :: items)

/-- Exactly `unsafe extern [ABI] { MEMBERS }` at the front of a sibling list.
The block uses the closing brace's start as child EOF, preserves the written
header and brace spans, and leaves following siblings untouched. -/
public inductive ExternBlockPrefix (shared : ForeignMemberGrammar) :
    List TokenTree → ExternBlock → List TokenTree → Prop where
  | block {unsafeSpan externSpan openBrace closeBrace : Span} {abi : Option ExternAbi}
      {abiTokens children rest : List TokenTree} {items : List ForeignItem}
      (writtenAbi : ExternAbiTokens abiTokens abi)
      (body : ForeignMembers shared closeBrace.startByte children.length children items) :
      ExternBlockPrefix shared
        (.leaf unsafeSpan (.word "unsafe") :: .leaf externSpan (.word "extern") ::
          (abiTokens ++ .group .brace openBrace closeBrace children :: rest))
        ⟨⟨unsafeSpan.startByte, closeBrace.endByte⟩, unsafeSpan, externSpan, abi,
          openBrace, closeBrace, items⟩ rest

end Silmaril.Languages.Rust.Grammar
