module

public import Silmaril.Languages.Rust.Grammar.MacroRules
import Silmaril.Proofs.Languages.Rust.Grammar.MacroRules

public section

namespace Silmaril.Languages.Rust.Grammar

/-- A successful checked definition derives the exact rule envelope.
Each child-forest premise is a delegated parser success at its own close byte. -/
theorem parseMacroRulesDefinition_sound {item : MacroRulesItem} {result : MacroRulesDefinition}
    (h : parseMacroRulesDefinition item = .ok result) :
    MacroRulesGrammar ParsedMacroRuleContents item result :=
  Proofs.Languages.Rust.Grammar.parseMacroRulesDefinition_sound h

/-- Every rule-envelope derivation whose child forests parse successfully is
recognized with the same AST and all of the original opaque item. -/
theorem parseMacroRulesDefinition_complete {item : MacroRulesItem} {result : MacroRulesDefinition}
    (h : MacroRulesGrammar ParsedMacroRuleContents item result) :
    parseMacroRulesDefinition item = .ok result :=
  Proofs.Languages.Rust.Grammar.parseMacroRulesDefinition_complete h

/-- The production repetition-tail parser recognizes exactly the declarative
operator and optional separator, recording their spans and leaving the suffix. -/
theorem parseMacroRepetitionTail_iff {eof : Nat} {trees rest : List TokenTree}
    {separator : Option MacroRuleToken} {op : MacroRepetitionOp} {span : Span} :
    parseMacroRepetitionTail eof trees = .ok (separator, op, span, rest) ↔
      MacroRepetitionTailPrefix trees separator op span rest :=
  Proofs.Languages.Rust.Grammar.parseMacroRepetitionTail_iff

end Silmaril.Languages.Rust.Grammar
