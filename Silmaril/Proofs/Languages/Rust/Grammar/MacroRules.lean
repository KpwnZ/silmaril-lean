module

public import Silmaril.Languages.Rust.Grammar.MacroRules
import all Silmaril.Languages.Rust.Grammar.MacroRules
import Silmaril.Languages.Rust.Token.CompoundPunctuation.Thms

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

private theorem parseRuleGroup_sound {side : MacroRuleSide} {eof : Nat} {what : String}
    {trees rest : List TokenTree} {group : MacroRuleGroup}
    (h : parseRuleGroup side eof what trees = .ok (group, rest)) :
    ∃ raw, trees = .group group.delimiter group.openSpan group.closeSpan raw :: rest ∧
      ParsedMacroRuleContents side group.closeSpan.startByte raw group.children := by
  unfold parseRuleGroup at h
  split at h
  · rename_i delim openSpan closeSpan children suffix
    cases bodyEq : parseMacroRuleContents side closeSpan.startByte children with
    | error err => simp [bodyEq, bind, Except.bind] at h
    | ok body =>
      simp [bodyEq, bind, Except.bind, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨children, rfl, bodyEq⟩
  · contradiction

private theorem parseRule_sound {eof : Nat} {trees rest : List TokenTree} {rule : MacroRule}
    (h : parseRule eof trees = .ok (rule, rest)) :
    MacroRulePrefix ParsedMacroRuleContents trees rule rest := by
  unfold parseRule at h
  cases leftEq : parseRuleGroup .matcher eof "a grouped macro matcher" trees with
  | error err => simp [leftEq, bind, Except.bind] at h
  | ok left =>
    obtain ⟨left, suffix⟩ := left
    obtain ⟨leftRaw, rfl, leftParsed⟩ := parseRuleGroup_sound leftEq
    cases left
    simp only [leftEq, bind, Except.bind] at h
    split at h
    · rename_i eqSpan gtSpan spacing afterArrow arrowEq
      have written := parseCompoundPunctuationPrefix_iff.mp arrowEq
      cases written
      cases rightEq : parseRuleGroup .transcriber eof "a grouped macro transcriber" afterArrow with
      | error err => simp [rightEq] at h
      | ok right =>
        obtain ⟨right, suffix⟩ := right
        obtain ⟨rightRaw, rfl, rightParsed⟩ := parseRuleGroup_sound rightEq
        cases right
        simp [rightEq, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .arm leftParsed rightParsed
    · contradiction

private theorem parseRule_complete {eof : Nat} {trees rest : List TokenTree} {rule : MacroRule}
    (h : MacroRulePrefix ParsedMacroRuleContents trees rule rest) :
    parseRule eof trees = .ok (rule, rest) := by
  cases h with
  | arm left right =>
    unfold ParsedMacroRuleContents at left right
    simp [parseRule, parseRuleGroup, parseCompoundPunctuationPrefix,
      bind, Except.bind, pure, Except.pure, left, right]

private theorem rule_progress {trees rest : List TokenTree} {rule : MacroRule}
    {Contents : MacroRuleContents} (h : MacroRulePrefix Contents trees rule rest) :
    rest.length < trees.length := by
  cases h
  simp only [List.length_cons]
  omega

private theorem parseTail_sound {eof fuel : Nat} {trees : List TokenTree}
    {rev rules : List (Span × MacroRule)} {trailing : Option Span}
    (h : parseRemainingRules eof fuel trees rev = .ok (rules, trailing)) :
    ∃ parsed, MacroRuleTail ParsedMacroRuleContents trees parsed trailing ∧
      rules = rev.reverse ++ parsed := by
  induction fuel generalizing trees rev with
  | zero =>
    unfold parseRemainingRules at h
    split at h
    · cases h
      exact ⟨[], .done, by simp⟩
    · cases h
      exact ⟨[], .trailing, by simp⟩
    all_goals contradiction
  | succ fuel ih =>
    unfold parseRemainingRules at h
    split at h
    · cases h
      exact ⟨[], .done, by simp⟩
    · cases h
      exact ⟨[], .trailing, by simp⟩
    · rename_i nextFuel semi spacing input notEmpty hFuel
      have hFuel := Nat.succ.inj hFuel
      subst nextFuel
      cases armEq : parseRule eof input with
      | error err => simp [armEq, bind, Except.bind] at h
      | ok arm =>
        obtain ⟨rule, rest⟩ := arm
        simp only [armEq, bind, Except.bind] at h
        obtain ⟨parsed, tail, rulesEq⟩ := ih h
        exact ⟨_, .next (parseRule_sound armEq) tail,
          by simpa [List.append_assoc] using rulesEq⟩
    all_goals contradiction

private theorem parseTail_complete {eof fuel : Nat} {trees : List TokenTree}
    {rev rules : List (Span × MacroRule)} {trailing : Option Span}
    (h : MacroRuleTail ParsedMacroRuleContents trees rules trailing) (budget : trees.length ≤ fuel) :
    parseRemainingRules eof fuel trees rev = .ok (rev.reverse ++ rules, trailing) := by
  induction h generalizing fuel rev with
  | done => simp [parseRemainingRules]
  | trailing => simp [parseRemainingRules]
  | @next semi spacing input rest rule remaining trailingSemi arm tail ih =>
    cases fuel with
    | zero => simp at budget
    | succ fuel =>
      have progress := rule_progress arm
      simp only [List.length_cons, Nat.succ_le_succ_iff] at budget
      have hArm := parseRule_complete (eof := eof) arm
      have hTail := ih (rev := (semi, rule) :: rev) (fuel := fuel) (by omega)
      cases arm
      simpa [parseRemainingRules, hArm, bind, Except.bind, List.append_assoc] using hTail

public theorem parseMacroRulesDefinition_sound {item : MacroRulesItem} {result : MacroRulesDefinition}
    (h : parseMacroRulesDefinition item = .ok result) :
    MacroRulesGrammar ParsedMacroRuleContents item result := by
  unfold parseMacroRulesDefinition at h
  cases armEq : parseRule item.payload.closeSpan.startByte item.payload.trees with
  | error err => simp [armEq, bind, Except.bind] at h
  | ok arm =>
    obtain ⟨first, rest⟩ := arm
    cases tailEq : parseRemainingRules item.payload.closeSpan.startByte rest.length rest [] with
    | error err => simp [armEq, tailEq, bind, Except.bind] at h
    | ok tail =>
      obtain ⟨rules, trailing⟩ := tail
      obtain ⟨parsed, tail, rfl⟩ := parseTail_sound tailEq
      simp [armEq, tailEq, bind, Except.bind, pure, Except.pure] at h
      subst result
      exact .definition (parseRule_sound armEq) tail

public theorem parseMacroRulesDefinition_complete {item : MacroRulesItem} {result : MacroRulesDefinition}
    (h : MacroRulesGrammar ParsedMacroRuleContents item result) :
    parseMacroRulesDefinition item = .ok result := by
  cases h with
  | definition arm tail =>
    simp [parseMacroRulesDefinition, parseRule_complete arm,
      parseTail_complete tail (Nat.le_refl _), bind, Except.bind, pure, Except.pure]

private theorem hasJointEquals_iff {spacing : Spacing} {rest : List TokenTree} :
    hasJointEquals spacing rest = true ↔ MacroJointEquals spacing rest := by
  constructor
  · intro h
    unfold hasJointEquals at h
    split at h
    · exact .adjacent
    · contradiction
  · intro h
    cases h
    rfl

private theorem repetitionOp_sound {trees rest : List TokenTree} {op : MacroRepetitionOp} {span : Span}
    (h : repetitionOp trees = some (op, span, rest)) :
    MacroRepetitionOperatorPrefix trees op span rest := by
  unfold repetitionOp at h
  split at h
  · split at h
    · contradiction
    · rename_i notAssignment
      cases h
      exact .star (fun joint => notAssignment (hasJointEquals_iff.mpr joint))
  · split at h
    · contradiction
    · rename_i notAssignment
      cases h
      exact .plus (fun joint => notAssignment (hasJointEquals_iff.mpr joint))
  · cases h
    exact .optional
  · contradiction

private theorem repetitionOp_complete {trees rest : List TokenTree} {op : MacroRepetitionOp} {span : Span}
    (h : MacroRepetitionOperatorPrefix trees op span rest) :
    repetitionOp trees = some (op, span, rest) := by
  cases h with
  | star standalone => simp [repetitionOp, mt hasJointEquals_iff.mp standalone]
  | plus standalone => simp [repetitionOp, mt hasJointEquals_iff.mp standalone]
  | optional => rfl

private theorem noLeadingOp_iff {trees : List TokenTree} :
    repetitionOp trees = none ↔ ¬ ∃ op span rest, MacroRepetitionOperatorPrefix trees op span rest := by
  constructor
  · rintro h ⟨op, span, rest, found⟩
    rw [repetitionOp_complete found] at h
    contradiction
  · intro missing
    cases h : repetitionOp trees with
    | none => rfl
    | some parsed =>
      obtain ⟨op, span, rest⟩ := parsed
      exact (missing ⟨op, span, rest, repetitionOp_sound h⟩).elim

private theorem lifetimeSeparator_iff {trees rest : List TokenTree} {separator : MacroRepetitionSeparator} :
    lifetimeSeparator trees = some (separator, rest) ↔
      MacroLifetimeSeparatorPrefix trees separator rest := by
  constructor
  · intro h
    unfold lifetimeSeparator at h
    split at h
    · split at h
      · rename_i adjacent
        cases h
        exact .lifetime adjacent
      · contradiction
    · contradiction
  · intro h
    cases h with
    | lifetime adjacent => simp [lifetimeSeparator, adjacent]

private theorem noLifetimeSeparator_iff {trees : List TokenTree} :
    lifetimeSeparator trees = none ↔ ¬ ∃ separator rest, MacroLifetimeSeparatorPrefix trees separator rest := by
  constructor
  · rintro h ⟨separator, rest, written⟩
    rw [lifetimeSeparator_iff.mpr written] at h
    contradiction
  · intro missing
    cases eq : lifetimeSeparator trees with
    | none => rfl
    | some parsed =>
      obtain ⟨separator, rest⟩ := parsed
      exact (missing ⟨separator, rest, lifetimeSeparator_iff.mp eq⟩).elim

private theorem parseRepetitionSeparator_iff {eof : Nat} {trees rest : List TokenTree}
    {separator : MacroRepetitionSeparator} :
    parseRepetitionSeparator eof trees = .ok (separator, rest) ↔
      MacroRepetitionSeparatorPrefix trees separator rest := by
  constructor
  · intro h
    unfold parseRepetitionSeparator at h
    cases compoundEq : parseCompoundPunctuationPrefix trees with
    | some parsed =>
      obtain ⟨punctuation, suffix⟩ := parsed
      simp [compoundEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .compound (parseCompoundPunctuationPrefix_iff.mp compoundEq)
    | none =>
      simp only [compoundEq] at h
      cases lifetimeEq : lifetimeSeparator trees with
      | some parsed =>
        obtain ⟨written, suffix⟩ := parsed
        simp [lifetimeEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .lifetime (lifetimeSeparator_iff.mp lifetimeEq)
      | none =>
        simp only [lifetimeEq] at h
        split at h
        · contradiction
        · rename_i sepSpan token suffix notDollar
          cases h
          exact .leaf notDollar (noLifetimeSeparator_iff.mp lifetimeEq)
            (parseCompoundPunctuationPrefix_eq_none_iff.mp compoundEq)
        · contradiction
  · intro h
    cases h with
    | lifetime written =>
      cases written with
      | lifetime adjacent => simp [parseRepetitionSeparator, parseCompoundPunctuationPrefix, lifetimeSeparator, adjacent]
    | compound written =>
      simp [parseRepetitionSeparator, parseCompoundPunctuationPrefix_iff.mpr written]
    | leaf notDollar noLifetime noCompound =>
      simp [parseRepetitionSeparator, noLifetimeSeparator_iff.mpr noLifetime,
        parseCompoundPunctuationPrefix_eq_none_iff.mpr noCompound]

public theorem parseMacroRepetitionTail_iff {eof : Nat} {trees rest : List TokenTree}
    {separator : Option MacroRepetitionSeparator} {op : MacroRepetitionOp} {span : Span} :
    parseMacroRepetitionTail eof trees = .ok (separator, op, span, rest) ↔
      MacroRepetitionTailPrefix trees separator op span rest := by
  constructor
  · intro h
    unfold parseMacroRepetitionTail at h
    cases leading : repetitionOp trees with
    | some parsed =>
      obtain ⟨first, firstSpan, suffix⟩ := parsed
      simp [leading, pure, Except.pure] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact .bare (repetitionOp_sound leading)
    | none =>
      cases sepEq : parseRepetitionSeparator eof trees with
      | error err => simp [leading, sepEq, bind, Except.bind] at h
      | ok parsed =>
        obtain ⟨sep, afterSep⟩ := parsed
        cases next : repetitionOp afterSep with
        | none => simp [leading, sepEq, next, bind, Except.bind] at h
        | some parsed =>
          obtain ⟨nextOp, nextSpan, suffix⟩ := parsed
          simp only [leading, sepEq, next, bind, Except.bind] at h
          split at h
          · contradiction
          · rename_i notOptional
            simp [pure, Except.pure] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact .separated (noLeadingOp_iff.mp leading) (parseRepetitionSeparator_iff.mp sepEq)
              (repetitionOp_sound next) (fun eq => notOptional (by rw [eq]; decide))
  · intro h
    cases h with
    | bare found =>
      simp [parseMacroRepetitionTail, repetitionOp_complete found, pure, Except.pure]
    | separated noLeading written found notOptional =>
      simp [parseMacroRepetitionTail, noLeadingOp_iff.mpr noLeading,
        (parseRepetitionSeparator_iff (eof := eof)).mpr written, repetitionOp_complete found,
        notOptional, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Rust.Grammar
