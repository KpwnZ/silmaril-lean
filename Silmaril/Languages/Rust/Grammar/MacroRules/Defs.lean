module

public import Silmaril.Languages.Rust.Syntax.MacroRules

/-! # Declarative envelope of a checked macro definition -/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- A relation for the complete child forest of a matcher or transcriber.
The byte position is the EOF of that forest. -/
abbrev MacroRuleContents := MacroRuleSide → Nat → List TokenTree → List MacroRuleTree → Prop

/-- A rule starts with a matcher group and ends at the transcriber group.
The delimiters are independent. The contents premises each use their own
closer's start byte. The arrow retains the two original punctuation spans. -/
inductive MacroRulePrefix (Contents : MacroRuleContents) :
    List TokenTree → MacroRule → List TokenTree → Prop where
  | arm {matcherDelim transcriberDelim : Delimiter}
      {matcherOpen matcherClose eqSpan gtSpan transcriberOpen transcriberClose : Span}
      {matcherTrees transcriberTrees rest : List TokenTree} {spacing : Spacing}
      {matcher transcriber : List MacroRuleTree}
      (left : Contents .matcher matcherClose.startByte matcherTrees matcher)
      (right : Contents .transcriber transcriberClose.startByte transcriberTrees transcriber) :
      MacroRulePrefix Contents
        (.group matcherDelim matcherOpen matcherClose matcherTrees :: .leaf eqSpan (.punct '=' .joint) ::
         .leaf gtSpan (.punct '>' spacing) ::
         .group transcriberDelim transcriberOpen transcriberClose transcriberTrees :: rest)
        ⟨⟨matcherDelim, matcherOpen, matcherClose, matcher⟩, eqSpan, gtSpan,
         ⟨transcriberDelim, transcriberOpen, transcriberClose, transcriber⟩⟩ rest

/-- The complete suffix after a first rule. Each further arm has a leading
semicolon, and a lone semicolon is the optional terminator inside the body. -/
inductive MacroRuleTail (Contents : MacroRuleContents) :
    List TokenTree → List (Span × MacroRule) → Option Span → Prop where
  | done : MacroRuleTail Contents [] [] none
  | trailing {semi : Span} {spacing : Spacing} :
      MacroRuleTail Contents [.leaf semi (.punct ';' spacing)] [] (some semi)
  | next {semi : Span} {spacing : Spacing} {trees rest : List TokenTree}
      {rule : MacroRule} {rules : List (Span × MacroRule)} {trailingSemi : Option Span}
      (arm : MacroRulePrefix Contents trees rule rest)
      (tail : MacroRuleTail Contents rest rules trailingSemi) :
      MacroRuleTail Contents (.leaf semi (.punct ';' spacing) :: trees)
        ((semi, rule) :: rules) trailingSemi

/-- A nonempty body consumes all of the existing item's payload. The original
opaque item, including its header and item terminator, is carried verbatim. -/
inductive MacroRulesGrammar (Contents : MacroRuleContents) :
    MacroRulesItem → MacroRulesDefinition → Prop where
  | definition {item : MacroRulesItem} {first : MacroRule} {rest : List TokenTree}
      {rules : List (Span × MacroRule)} {trailingSemi : Option Span}
      (arm : MacroRulePrefix Contents item.payload.trees first rest)
      (tail : MacroRuleTail Contents rest rules trailingSemi) :
      MacroRulesGrammar Contents item ⟨item, first, rules, trailingSemi⟩

/-- The first punctuation can join an immediately following equals leaf. -/
inductive MacroJointEquals : Spacing → List TokenTree → Prop where
  | adjacent {span : Span} {spacing : Spacing} {rest : List TokenTree} :
      MacroJointEquals .joint (.leaf span (.punct '=' spacing) :: rest)

/-- A standalone repetition operator. Joint `*=` and `+=` are excluded. -/
inductive MacroRepetitionOperatorPrefix :
    List TokenTree → MacroRepetitionOp → Span → List TokenTree → Prop where
  | star {span : Span} {spacing : Spacing} {rest : List TokenTree}
      (standalone : ¬ MacroJointEquals spacing rest) :
      MacroRepetitionOperatorPrefix (.leaf span (.punct '*' spacing) :: rest) .zeroOrMore span rest
  | plus {span : Span} {spacing : Spacing} {rest : List TokenTree}
      (standalone : ¬ MacroJointEquals spacing rest) :
      MacroRepetitionOperatorPrefix (.leaf span (.punct '+' spacing) :: rest) .oneOrMore span rest
  | optional {span : Span} {spacing : Spacing} {rest : List TokenTree} :
      MacroRepetitionOperatorPrefix (.leaf span (.punct '?' spacing) :: rest) .zeroOrOne span rest

/-- Syntax after a repetition's closing parenthesis. A leading operator takes
precedence over a separator. The separator is a single non-dollar leaf and
requires `*` or `+`. Both forms preserve the exact sibling suffix. -/
inductive MacroRepetitionTailPrefix :
    List TokenTree → Option MacroRuleToken → MacroRepetitionOp → Span → List TokenTree → Prop where
  | bare {trees rest : List TokenTree} {op : MacroRepetitionOp} {span : Span}
      (operator : MacroRepetitionOperatorPrefix trees op span rest) :
      MacroRepetitionTailPrefix trees none op span rest
  | separated {leaf : Leaf} {sepSpan opSpan : Span} {trees rest : List TokenTree}
      {op : MacroRepetitionOp}
      (notDollar : ∀ spacing, leaf ≠ .punct '$' spacing)
      (noLeadingOp : ¬ ∃ first firstSpan suffix,
        MacroRepetitionOperatorPrefix (.leaf sepSpan leaf :: trees) first firstSpan suffix)
      (operator : MacroRepetitionOperatorPrefix trees op opSpan rest)
      (notOptional : op ≠ .zeroOrOne) :
      MacroRepetitionTailPrefix (.leaf sepSpan leaf :: trees) (some ⟨sepSpan, leaf⟩) op opSpan rest

end Silmaril.Languages.Rust.Grammar
