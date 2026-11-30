module

public import Silmaril.Languages.Rust.Grammar.MacroRules
import Silmaril.Proofs.Languages.Rust.Grammar.MacroRules
import Silmaril.Proofs.Languages.Rust.Grammar.MacroRules.Contents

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
    {separator : Option MacroRepetitionSeparator} {op : MacroRepetitionOp} {span : Span} :
    parseMacroRepetitionTail eof trees = .ok (separator, op, span, rest) ↔
      MacroRepetitionTailPrefix trees separator op span rest :=
  Proofs.Languages.Rust.Grammar.parseMacroRepetitionTail_iff

/-- The production child parser and the independent recursive grammar agree
on the exact forest for either side. The parser's tree count supplies the
entire fuel bound. -/
theorem parseMacroRuleContents_iff {side : MacroRuleSide} {eof : Nat}
    {trees : List TokenTree} {result : List MacroRuleTree} :
    parseMacroRuleContents side eof trees = .ok result ↔ MacroRuleForest side eof trees result :=
  Proofs.Languages.Rust.Grammar.parseMacroRuleContents_iff

/-- The checked item parser agrees with the full rule grammar, including
recursively specified matcher and transcriber contents. -/
theorem parseMacroRulesDefinition_iff {item : MacroRulesItem} {result : MacroRulesDefinition} :
    parseMacroRulesDefinition item = .ok result ↔ MacroRulesGrammar MacroRuleForest item result :=
  Proofs.Languages.Rust.Grammar.parseMacroRulesDefinition_iff

end Silmaril.Languages.Rust.Grammar
