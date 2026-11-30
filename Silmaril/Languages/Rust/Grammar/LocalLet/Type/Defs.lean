module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Defs

/-!
# Scoped initialized local let annotations

The terminals are unit and one unqualified, argument-free identifier. A
reference may wrap any annotation in the fragment and may carry `mut`.
References with a written lifetime and other production types are outside
this proof's scope. The initializer equals sign is a boundary, left in the
suffix. The index counts type constructors on the single spine.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- From immediately after the annotation colon through one type, leaving
the written initializer equals sign and all subsequent tokens untouched. -/
inductive LetTypePrefix : List TokenTree → Ty → List TokenTree → Nat → Prop where
  | unit {openSpan closeSpan equalsSpan : Span} {rest initInput : List TokenTree} :
      LetEquals rest equalsSpan initInput →
      LetTypePrefix (.group .paren openSpan closeSpan [] :: rest)
        (.unit ⟨openSpan.startByte, closeSpan.endByte⟩) rest 1
  | named {span equalsSpan : Span} {spelling : String} {name : Ident}
      {rest initInput : List TokenTree} :
      FnTypeParamIdent span spelling name → LetEquals rest equalsSpan initInput →
      LetTypePrefix (.leaf span (.word spelling) :: rest) (.path span name []) rest 1
  | sharedRef {amp : Span} {spacing : Spacing} {input rest : List TokenTree}
      {pointee : Ty} {depth : Nat} :
      LetTypePrefix input pointee rest depth →
      LetTypePrefix (.leaf amp (.punct '&' spacing) :: input)
        (.ref ⟨amp.startByte, pointee.span.endByte⟩ none .immutable pointee) rest (depth + 1)
  | mutableRef {amp mutSpan : Span} {spacing : Spacing} {input rest : List TokenTree}
      {pointee : Ty} {depth : Nat} :
      LetTypePrefix input pointee rest depth →
      LetTypePrefix (.leaf amp (.punct '&' spacing) :: .leaf mutSpan (.word "mut") :: input)
        (.ref ⟨amp.startByte, pointee.span.endByte⟩ none .mutable pointee) rest (depth + 1)

/-- The independent type step used by the statement grammar. The type leaves
the enclosing cursor's EOF byte unchanged. -/
abbrev ScopedLetType (eofByte : Nat) (adequate : Nat → Prop) (input : List TokenTree) (ty : Ty)
    (rest : List TokenTree) (endByte : Nat) : Prop :=
  endByte = eofByte ∧ ∃ depth, LetTypePrefix input ty rest depth ∧ adequate depth

/-- Independent input scope through the optional annotation. It makes no
assumption about initializer parsing or the presence of a final semicolon. -/
inductive ScopedLocalLetHead (eofByte : Nat) : List TokenTree → Prop where
  | head {letSpan : Span} {patternInput afterPattern afterAnnotation : List TokenTree}
      {pat : Pattern} {annotation : Option Ty} {initEof : Nat} :
      PatternPrefix patternInput pat afterPattern →
      LetAnnotation (ScopedLetType eofByte (fun _ => True)) eofByte
        afterPattern annotation afterAnnotation initEof →
      ScopedLocalLetHead eofByte (.leaf letSpan (.word "let") :: patternInput)

/-- The initialized statement grammar with independent pattern and type
steps and the original production initializer, through the written semicolon. -/
abbrev ScopedInitializedLet (fuel eofByte : Nat) :=
  InitializedLetPrefix (ScopedLetType eofByte (· ≤ fuel))
    (fun initEof input expr rest => Parser.localLetInitPrefix fuel initEof input = .ok (expr, rest))
    eofByte

end Silmaril.Languages.Rust.Grammar
