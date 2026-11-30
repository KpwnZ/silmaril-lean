module

public import Silmaril.Languages.Rust.Syntax.MacroRules
public import Silmaril.Languages.Rust.Grammar.Rules

/-! # Declarative grammar of a checked macro definition -/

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

/-- The grouped projection of one lifetime token begins with a joint
apostrophe and has adjacent apostrophe and name ranges. -/
inductive MacroLifetimeSeparatorPrefix :
    List TokenTree → MacroRepetitionSeparator → List TokenTree → Prop where
  | lifetime {apostropheSpan nameSpan : Span} {name : String} {rest : List TokenTree}
      (adjacent : apostropheSpan.endByte = nameSpan.startByte) :
      MacroLifetimeSeparatorPrefix
        (.leaf apostropheSpan (.punct '\'' .joint) :: .leaf nameSpan (.word name) :: rest)
        (.lifetime apostropheSpan nameSpan name) rest

/-- A whole lifetime or compound takes precedence over the single-leaf form. -/
inductive MacroRepetitionSeparatorPrefix :
    List TokenTree → MacroRepetitionSeparator → List TokenTree → Prop where
  | lifetime {trees rest : List TokenTree} {separator : MacroRepetitionSeparator}
      (written : MacroLifetimeSeparatorPrefix trees separator rest) :
      MacroRepetitionSeparatorPrefix trees separator rest
  | compound {trees rest : List TokenTree} {punctuation : CompoundPunctuation}
      (written : CompoundPunctuationPrefix trees punctuation rest) :
      MacroRepetitionSeparatorPrefix trees (.compound punctuation) rest
  | leaf {span : Span} {token : Leaf} {rest : List TokenTree}
      (notDollar : ∀ spacing, token ≠ .punct '$' spacing)
      (noLifetime : ¬ ∃ separator suffix, MacroLifetimeSeparatorPrefix (.leaf span token :: rest) separator suffix)
      (noCompound : ¬ ∃ punctuation suffix, CompoundPunctuationPrefix (.leaf span token :: rest) punctuation suffix) :
      MacroRepetitionSeparatorPrefix (.leaf span token :: rest) (.leaf ⟨span, token⟩) rest

/-- Syntax after a repetition's closing parenthesis. A leading operator takes
precedence over a separator. A separated repetition requires `*` or `+`,
and both forms preserve the exact sibling suffix. -/
inductive MacroRepetitionTailPrefix :
    List TokenTree → Option MacroRepetitionSeparator → MacroRepetitionOp → Span → List TokenTree → Prop where
  | bare {trees rest : List TokenTree} {op : MacroRepetitionOp} {span : Span}
      (operator : MacroRepetitionOperatorPrefix trees op span rest) :
      MacroRepetitionTailPrefix trees none op span rest
  | separated {trees afterSep rest : List TokenTree} {separator : MacroRepetitionSeparator}
      {op : MacroRepetitionOp} {opSpan : Span}
      (noLeadingOp : ¬ ∃ first firstSpan suffix,
        MacroRepetitionOperatorPrefix trees first firstSpan suffix)
      (written : MacroRepetitionSeparatorPrefix trees separator afterSep)
      (operator : MacroRepetitionOperatorPrefix afterSep op opSpan rest)
      (notOptional : op ≠ .zeroOrOne) :
      MacroRepetitionTailPrefix trees (some separator) op opSpan rest

/-- The canonical fragment spellings of the checked grammar. -/
def macroFragmentSpecifiers : List String :=
  ["block", "expr", "expr_2021", "ident", "item", "lifetime", "literal", "meta",
   "pat", "pat_param", "path", "stmt", "tt", "ty", "vis"]

/-- An inventory member can also be written with a raw identifier marker. -/
def MacroFragmentSpecifier (spelling : String) : Prop :=
  (rawIdentText spelling).getD spelling ∈ macroFragmentSpecifiers

/-- The prefix after a dollar in a binding or reference. Word leaves carry
their original spelling, including a raw identifier marker if present. -/
inductive MacroMetavariablePrefix (dollarSpan : Span) :
    MacroRuleSide → List TokenTree → MacroRuleTree → List TokenTree → Prop where
  | binding {nameSpan colonSpan fragmentSpan : Span} {name fragment : String}
      {spacing : Spacing} {rest : List TokenTree}
      (ordinaryName : name ≠ "crate") (fragmentSpec : MacroFragmentSpecifier fragment) :
      MacroMetavariablePrefix dollarSpan .matcher
        (.leaf nameSpan (.word name) :: .leaf colonSpan (.punct ':' spacing) ::
         .leaf fragmentSpan (.word fragment) :: rest)
        (.binding dollarSpan nameSpan name colonSpan fragmentSpan fragment) rest
  | reference {nameSpan : Span} {name : String} {rest : List TokenTree}
      (ordinaryName : name ≠ "crate") :
      MacroMetavariablePrefix dollarSpan .transcriber (.leaf nameSpan (.word name) :: rest)
        (.reference dollarSpan nameSpan name) rest

/-- The complete child forest for one side of an arm. Each recursive child
forest uses its own closer as EOF. Each sibling continuation uses the enclosing
EOF and consumes precisely the suffix left by its preceding node. -/
inductive MacroRuleForest (side : MacroRuleSide) :
    Nat → List TokenTree → List MacroRuleTree → Prop where
  | nil {eof : Nat} : MacroRuleForest side eof [] []
  | token {eof : Nat} {span : Span} {leaf : Leaf}
      {rest : List TokenTree} {tail : List MacroRuleTree}
      (notDollar : ∀ spacing, leaf ≠ .punct '$' spacing)
      (siblings : MacroRuleForest side eof rest tail) :
      MacroRuleForest side eof (.leaf span leaf :: rest) (.token ⟨span, leaf⟩ :: tail)
  | group {eof : Nat} {delim : Delimiter} {openSpan closeSpan : Span}
      {children rest : List TokenTree} {body tail : List MacroRuleTree}
      (inside : MacroRuleForest side closeSpan.startByte children body)
      (siblings : MacroRuleForest side eof rest tail) :
      MacroRuleForest side eof (.group delim openSpan closeSpan children :: rest)
        (.group delim openSpan closeSpan body :: tail)
  | metavariable {eof : Nat} {dollarSpan : Span} {spacing : Spacing}
      {trees rest : List TokenTree} {node : MacroRuleTree} {tail : List MacroRuleTree}
      (occurrence : MacroMetavariablePrefix dollarSpan side trees node rest)
      (siblings : MacroRuleForest side eof rest tail) :
      MacroRuleForest side eof (.leaf dollarSpan (.punct '$' spacing) :: trees) (node :: tail)
  | repetition {eof : Nat} {dollarSpan openSpan closeSpan opSpan : Span} {spacing : Spacing}
      {children afterGroup rest : List TokenTree} {body tail : List MacroRuleTree}
      {separator : Option MacroRepetitionSeparator} {op : MacroRepetitionOp}
      (nonemptyMatcher : side = .matcher → children ≠ [])
      (inside : MacroRuleForest side closeSpan.startByte children body)
      (operator : MacroRepetitionTailPrefix afterGroup separator op opSpan rest)
      (siblings : MacroRuleForest side eof rest tail) :
      MacroRuleForest side eof
        (.leaf dollarSpan (.punct '$' spacing) :: .group .paren openSpan closeSpan children :: afterGroup)
        (.repetition dollarSpan openSpan closeSpan body separator op opSpan :: tail)

end Silmaril.Languages.Rust.Grammar
