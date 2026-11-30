module

public import Silmaril.Languages.Rust.Grammar.MacroRules
import all Silmaril.Languages.Rust.Grammar.MacroRules
import Silmaril.Proofs.Languages.Rust.Grammar.MacroRules

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

private theorem isFragment_iff {spelling : String} :
    isFragment spelling = true ↔ MacroFragmentSpecifier spelling := by
  simp [isFragment, MacroFragmentSpecifier]

private theorem parseBinding_sound {eof : Nat} {dollar nameSpan : Span} {name : String}
    {input rest : List TokenTree} {node : MacroRuleTree}
    (h : parseBinding eof dollar nameSpan name input = .ok (node, rest)) :
    ∃ colonSpan spacing fragmentSpan fragment,
      input = .leaf colonSpan (.punct ':' spacing) :: .leaf fragmentSpan (.word fragment) :: rest ∧
      node = .binding dollar nameSpan name colonSpan fragmentSpan fragment ∧
      MacroFragmentSpecifier fragment := by
  unfold parseBinding at h
  split at h
  · rename_i colonSpan spacing afterColon
    split at h
    · rename_i fragmentSpan fragment suffix
      by_cases known : isFragment fragment = true
      · simp [known, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨colonSpan, spacing, fragmentSpan, fragment, rfl, rfl, isFragment_iff.mp known⟩
      · simp [known, bind, Except.bind] at h
    · split at h <;> simp [bind, Except.bind] at h
  · split at h <;> simp [bind, Except.bind] at h

private theorem parseMetavariable_sound {side : MacroRuleSide} {eof : Nat} {dollar : Span}
    {trees rest : List TokenTree} {node : MacroRuleTree}
    (h : parseMetavariable side eof dollar trees = .ok (node, rest)) :
    MacroMetavariablePrefix dollar side trees node rest := by
  unfold parseMetavariable at h
  split at h
  · contradiction
  · rename_i nameSpan name afterName ordinaryName
    cases side with
    | matcher =>
      obtain ⟨colonSpan, spacing, fragmentSpan, fragment, rfl, rfl, spec⟩ := parseBinding_sound h
      exact .binding (by intro eq; subst name; exact ordinaryName rfl) spec
    | transcriber =>
      simp [pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .reference (by intro eq; subst name; exact ordinaryName rfl)
  all_goals contradiction

private theorem parseMetavariable_complete {side : MacroRuleSide} {eof : Nat} {dollar : Span}
    {trees rest : List TokenTree} {node : MacroRuleTree}
    (h : MacroMetavariablePrefix dollar side trees node rest) :
    parseMetavariable side eof dollar trees = .ok (node, rest) := by
  cases h with
  | binding ordinaryName spec =>
    simp [parseMetavariable, parseBinding, isFragment_iff.mpr spec, pure, Except.pure]
  | reference ordinaryName =>
    simp [parseMetavariable, pure, Except.pure]

private theorem metavariable_progress {dollar : Span} {side : MacroRuleSide}
    {trees rest : List TokenTree} {node : MacroRuleTree}
    (h : MacroMetavariablePrefix dollar side trees node rest) :
    forestCount rest < forestCount trees := by
  cases h <;> simp [forestCount, treeCount] <;> omega

private theorem operator_progress {trees rest : List TokenTree} {op : MacroRepetitionOp} {span : Span}
    (h : MacroRepetitionOperatorPrefix trees op span rest) :
    forestCount rest < forestCount trees := by
  cases h <;> simp [forestCount, treeCount]

private theorem separator_progress {trees rest : List TokenTree} {separator : MacroRepetitionSeparator}
    (h : MacroRepetitionSeparatorPrefix trees separator rest) :
    forestCount rest < forestCount trees := by
  cases h with
  | leaf => simp [forestCount, treeCount]
  | lifetime written => cases written; simp only [forestCount, treeCount]; omega
  | compound written => cases written <;> simp only [forestCount, treeCount] <;> omega

private theorem repetitionTail_progress {trees rest : List TokenTree}
    {separator : Option MacroRepetitionSeparator}
    {op : MacroRepetitionOp} {span : Span}
    (h : MacroRepetitionTailPrefix trees separator op span rest) :
    forestCount rest < forestCount trees := by
  cases h with
  | bare op => exact operator_progress op
  | separated _ written op _ => exact Nat.lt_trans (operator_progress op) (separator_progress written)

private theorem parseCons_sound
    {head : Except Diagnostic (MacroRuleTree × List TokenTree)}
    {parseRest : List TokenTree → Except Diagnostic (List MacroRuleTree)}
    {result : List MacroRuleTree}
    (h : (do
      let (node, rest) ← head
      return node :: (← parseRest rest)) = .ok result) :
    ∃ node rest tail, head = .ok (node, rest) ∧ parseRest rest = .ok tail ∧
      result = node :: tail := by
  cases head with
  | error err => simp [bind, Except.bind] at h
  | ok parsed =>
    obtain ⟨node, rest⟩ := parsed
    cases tailEq : parseRest rest with
    | error err => simp [tailEq, bind, Except.bind] at h
    | ok tail =>
      simp [tailEq, bind, Except.bind, pure, Except.pure] at h
      exact ⟨node, rest, tail, rfl, tailEq, h.symm⟩

private theorem parseTrees_sound {side : MacroRuleSide} {eof fuel : Nat}
    {trees : List TokenTree} {result : List MacroRuleTree}
    (h : parseTrees side eof fuel trees = .ok result) :
    MacroRuleForest side eof trees result := by
  induction fuel generalizing eof trees result with
  | zero =>
    cases trees with
    | nil => cases h; exact .nil
    | cons tree rest => simp [parseTrees] at h
  | succ fuel ih =>
    cases trees with
    | nil => cases h; exact .nil
    | cons tree input =>
      simp only [parseTrees] at h
      split at h
      · rename_i dollar spacing openSpan closeSpan children afterGroup
        have nonempty : side = .matcher → children ≠ [] := by
          intro sideEq empty
          subst side children
          simp [bind, Except.bind] at h
        have repetitionEq : (do
            let body ← parseTrees side closeSpan.startByte fuel children
            let (sep, op, span, suffix) ← parseMacroRepetitionTail eof afterGroup
            let tail ← parseTrees side eof fuel suffix
            pure (MacroRuleTree.repetition dollar openSpan closeSpan body sep op span :: tail)) =
            .ok result := by
          cases side
          · simpa [List.isEmpty_eq_false_iff.mpr (nonempty rfl), bind, Except.bind, pure, Except.pure] using h
          · simpa [bind, Except.bind, pure, Except.pure] using h
        cases childEq : parseTrees side closeSpan.startByte fuel children with
        | error err => simp [childEq, bind, Except.bind] at repetitionEq
        | ok body =>
          cases opEq : parseMacroRepetitionTail eof afterGroup with
          | error err => simp [childEq, opEq, bind, Except.bind] at repetitionEq
          | ok parsed =>
            obtain ⟨sep, op, span, suffix⟩ := parsed
            cases tailEq : parseTrees side eof fuel suffix with
            | error err => simp [childEq, opEq, tailEq, bind, Except.bind] at repetitionEq
            | ok tail =>
              simp [childEq, opEq, tailEq, bind, Except.bind, pure, Except.pure] at repetitionEq
              subst result
              exact .repetition nonempty (ih childEq) (parseMacroRepetitionTail_iff.mp opEq) (ih tailEq)
      · obtain ⟨node, rest, tail, nodeEq, tailEq, rfl⟩ := parseCons_sound h
        exact .metavariable (parseMetavariable_sound nodeEq) (ih tailEq)
      · rename_i span leaf notDollar notRepetition
        cases tailEq : parseTrees side eof fuel input with
        | error err => simp [tailEq, bind, Except.bind, pure, Except.pure] at h
        | ok tail =>
          simp [tailEq, bind, Except.bind, pure, Except.pure] at h
          subst result
          exact .token notDollar (ih tailEq)
      · rename_i delim openSpan closeSpan children
        cases childEq : parseTrees side closeSpan.startByte fuel children with
        | error err => simp [childEq, bind, Except.bind] at h
        | ok body =>
          cases tailEq : parseTrees side eof fuel input with
          | error err => simp [childEq, tailEq, bind, Except.bind, pure, Except.pure] at h
          | ok tail =>
            simp [childEq, tailEq, bind, Except.bind, pure, Except.pure] at h
            subst result
            exact .group (ih childEq) (ih tailEq)

private theorem parseTrees_complete {side : MacroRuleSide} {eof fuel : Nat}
    {trees : List TokenTree} {result : List MacroRuleTree}
    (h : MacroRuleForest side eof trees result) (budget : forestCount trees ≤ fuel) :
    parseTrees side eof fuel trees = .ok result := by
  induction h generalizing fuel with
  | nil => cases fuel <;> rfl
  | @token eof span leaf rest tail notDollar siblings ih =>
    cases fuel with
    | zero => simp [forestCount, treeCount] at budget
    | succ fuel =>
      simp only [forestCount, treeCount] at budget
      have tailEq := ih (fuel := fuel) (by omega)
      simp only [parseTrees]
      split
      · rename_i eq
        exact (notDollar _ (TokenTree.leaf.inj eq).2).elim
      · rename_i eq notParen
        exact (notDollar _ (TokenTree.leaf.inj eq).2).elim
      · rename_i eq notRepetition
        obtain ⟨rfl, rfl⟩ := TokenTree.leaf.inj eq
        simp [tailEq, bind, Except.bind, pure, Except.pure]
      · contradiction
  | @group eof delim openSpan closeSpan children rest body tail inside siblings ihBody ihTail =>
    cases fuel with
    | zero => simp [forestCount, treeCount] at budget
    | succ fuel =>
      simp only [forestCount, treeCount] at budget
      have bodyEq := ihBody (fuel := fuel) (by omega)
      have tailEq := ihTail (fuel := fuel) (by omega)
      simp [parseTrees, bodyEq, tailEq, bind, Except.bind, pure, Except.pure]
  | @metavariable eof dollar spacing trees rest node tail occurrence siblings ih =>
    cases fuel with
    | zero => simp [forestCount, treeCount] at budget
    | succ fuel =>
      simp only [forestCount, treeCount] at budget
      have progress := metavariable_progress occurrence
      have nodeEq := parseMetavariable_complete (eof := eof) occurrence
      have tailEq := ih (fuel := fuel) (by omega)
      cases occurrence <;> simp [parseTrees, nodeEq, tailEq, bind, Except.bind, pure, Except.pure]
  | @repetition eof dollar openSpan closeSpan opSpan spacing children afterGroup rest body tail
      sep op nonempty inside operator siblings ihBody ihTail =>
    cases fuel with
    | zero => simp [forestCount, treeCount] at budget
    | succ fuel =>
      simp only [forestCount, treeCount] at budget
      have progress := repetitionTail_progress operator
      have bodyEq := ihBody (fuel := fuel) (by omega)
      have tailEq := ihTail (fuel := fuel) (by omega)
      have opEq := (parseMacroRepetitionTail_iff (eof := eof)).mpr operator
      cases side with
      | matcher =>
        simp [parseTrees, List.isEmpty_eq_false_iff.mpr (nonempty rfl), bodyEq, opEq, tailEq,
          bind, Except.bind, pure, Except.pure]
      | transcriber =>
        simp [parseTrees, bodyEq, opEq, tailEq, bind, Except.bind, pure, Except.pure]

public theorem parseMacroRuleContents_iff {side : MacroRuleSide} {eof : Nat}
    {trees : List TokenTree} {result : List MacroRuleTree} :
    parseMacroRuleContents side eof trees = .ok result ↔ MacroRuleForest side eof trees result :=
  ⟨parseTrees_sound, fun derivation => parseTrees_complete derivation (Nat.le_refl _)⟩

private theorem mapRule {Contents Other : MacroRuleContents}
    (contents : ∀ {side eof trees body}, Contents side eof trees body → Other side eof trees body)
    {trees rest : List TokenTree} {arm : MacroRule} (h : MacroRulePrefix Contents trees arm rest) :
    MacroRulePrefix Other trees arm rest := by
  cases h with
  | arm lhs rhs => exact .arm (contents lhs) (contents rhs)

private theorem mapRuleTail {Contents Other : MacroRuleContents}
    (contents : ∀ {side eof trees body}, Contents side eof trees body → Other side eof trees body)
    {trees : List TokenTree} {rules : List (Span × MacroRule)} {semi : Option Span}
    (h : MacroRuleTail Contents trees rules semi) : MacroRuleTail Other trees rules semi := by
  induction h with
  | done => exact .done
  | trailing => exact .trailing
  | next arm _ ih => exact .next (mapRule contents arm) ih

private theorem mapDefinition {Contents Other : MacroRuleContents}
    (contents : ∀ {side eof trees body}, Contents side eof trees body → Other side eof trees body)
    {item : MacroRulesItem} {result : MacroRulesDefinition} (h : MacroRulesGrammar Contents item result) :
    MacroRulesGrammar Other item result := by
  cases h with
  | definition arm tail => exact .definition (mapRule contents arm) (mapRuleTail contents tail)

public theorem parseMacroRulesDefinition_iff {item : MacroRulesItem} {result : MacroRulesDefinition} :
    parseMacroRulesDefinition item = .ok result ↔ MacroRulesGrammar MacroRuleForest item result :=
  ⟨fun h => mapDefinition (fun h => parseMacroRuleContents_iff.mp h) (parseMacroRulesDefinition_sound h),
   fun h => parseMacroRulesDefinition_complete (mapDefinition (fun h => parseMacroRuleContents_iff.mpr h) h)⟩

end Silmaril.Proofs.Languages.Rust.Grammar
