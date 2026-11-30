module

public import Silmaril.Languages.Rust.Syntax.Items
public import Silmaril.Languages.Rust.Token.CompoundPunctuation.Defs

/-! # Written syntax of checked `macro_rules!` bodies -/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- One spanned token leaf, with its original spelling and punctuation spacing. -/
structure MacroRuleToken where
  span : Span
  leaf : Leaf
  deriving Repr

/-- A separator is a single leaf, a lifetime, or selected compound punctuation.
Each form retains the original grouped leaf spans. -/
inductive MacroRepetitionSeparator where
  | leaf (token : MacroRuleToken)
  | lifetime (apostropheSpan nameSpan : Span) (name : String)
  | compound (punctuation : CompoundPunctuation)
  deriving Repr

/-- The full written range, including the apostrophe of a lifetime. -/
def MacroRepetitionSeparator.span : MacroRepetitionSeparator → Span
  | .leaf token => token.span
  | .lifetime apostropheSpan nameSpan _ => ⟨apostropheSpan.startByte, nameSpan.endByte⟩
  | .compound punctuation => punctuation.span

/-- The role of a group within a rule determines how it reads metavariables. -/
inductive MacroRuleSide where
  | matcher
  | transcriber
  deriving DecidableEq, Repr

inductive MacroRepetitionOp where
  | zeroOrMore
  | oneOrMore
  | zeroOrOne
  deriving DecidableEq, Repr

/-- An ordinary token, nested group, matcher binding, transcriber reference,
or repetition. The name and fragment fields retain their written spellings. -/
inductive MacroRuleTree where
  | token (token : MacroRuleToken)
  | group (delimiter : Delimiter) (openSpan closeSpan : Span) (children : List MacroRuleTree)
  | binding (dollarSpan nameSpan : Span) (name : String)
      (colonSpan fragmentSpan : Span) (fragment : String)
  | reference (dollarSpan nameSpan : Span) (name : String)
  | repetition (dollarSpan openSpan closeSpan : Span) (children : List MacroRuleTree)
      (separator : Option MacroRepetitionSeparator) (op : MacroRepetitionOp) (opSpan : Span)
  deriving Repr

/-- The written outer group of a matcher or transcriber. -/
structure MacroRuleGroup where
  delimiter : Delimiter
  openSpan : Span
  closeSpan : Span
  children : List MacroRuleTree
  deriving Repr

/-- One matcher/transcriber pair with the spans of the adjacent `=` and `>`. -/
structure MacroRule where
  matcher : MacroRuleGroup
  equalsSpan : Span
  greaterSpan : Span
  transcriber : MacroRuleGroup
  deriving Repr

/-- A nonempty list of rules for a previously parsed item. Each remaining rule
is paired with its preceding semicolon. The trailing semicolon inside the
payload is distinct from the item terminator stored in `item`. -/
structure MacroRulesDefinition where
  item : MacroRulesItem
  first : MacroRule
  rest : List (Span × MacroRule)
  trailingSemiSpan : Option Span
  deriving Repr

end Silmaril.Languages.Rust
