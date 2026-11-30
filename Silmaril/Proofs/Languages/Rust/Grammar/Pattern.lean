module

public import Silmaril.Languages.Rust.Grammar.Pattern.Defs
public import Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Proofs.Languages.Rust.Grammar.FnTypeParams
import all Silmaril.Proofs.Languages.Rust.Grammar.SimplePath

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser

private theorem word_some {wordText : String} {trees : List TokenTree} {eof : Nat}
    {span : Span} {after : Cursor} (h : word wordText ⟨trees, eof⟩ = some (span, after)) :
    ∃ rest, trees = .leaf span (.word wordText) :: rest ∧ after = ⟨rest, eof⟩ := by
  unfold word at h
  split at h
  · split at h
    · rename_i same
      simp at same
      subst wordText
      cases h
      exact ⟨_, by assumption, rfl⟩
    · contradiction
  · contradiction

private theorem patternIdentWords {span : Span} {text : String} {name : Ident}
    (h : PatternIdent span text name) : text ≠ "_" ∧ text ≠ "mut" := by
  cases h with
  | plain _ _ noWildcard unreserved =>
    exact ⟨noWildcard, fun h => by subst h; contradiction⟩
  | raw raw _ _ _ =>
    constructor <;> intro eq <;> subst eq <;> contradiction

private theorem checkPatternPath_iff {trees : List TokenTree} {eof : Nat} :
    checkPatternPath ⟨trees, eof⟩ = .ok () ↔ ¬ PatternPathStart trees := by
  constructor
  · intro checked start
    cases start with
    | angle => simp [checkPatternPath, punct, throw] at checked
    | separator sep =>
      simp [checkPatternPath, colonColon, splitSeparator_iff.mpr sep, throw] at checked
  · intro clear
    have noColons := splitSeparator_none.mpr
      (fun ⟨_, _, sep⟩ => clear (.separator sep))
    have noAngle : punct '<' ⟨trees, eof⟩ = none := by
      cases found : punct '<' ⟨trees, eof⟩ with
      | none => rfl
      | some result =>
        obtain ⟨span, after⟩ := result
        obtain ⟨spacing, rest, rfl, _⟩ := punct_some found
        exact (clear .angle).elim
    simp [checkPatternPath, colonColon, noColons, noAngle, pure, Except.pure]

private theorem checkPatternPath_word {span : Span} {name : String} {rest : List TokenTree}
    {eof : Nat} : checkPatternPath ⟨.leaf span (.word name) :: rest, eof⟩ = .ok () := by
  apply checkPatternPath_iff.mpr
  intro blocked
  cases blocked with
  | separator sep => cases sep

private theorem checkPatternPath_group {delim : Delimiter} {openSpan closeSpan : Span}
    {inside rest : List TokenTree} {eof : Nat} :
    checkPatternPath ⟨.group delim openSpan closeSpan inside :: rest, eof⟩ = .ok () := by
  apply checkPatternPath_iff.mpr
  intro blocked
  cases blocked with
  | separator sep => cases sep

private theorem groupParen_some {trees : List TokenTree} {eof : Nat} {openSpan closeSpan : Span}
    {inside after : Cursor}
    (h : groupTokens .paren ⟨trees, eof⟩ = some (openSpan, closeSpan, inside, after)) :
    ∃ children rest, trees = .group .paren openSpan closeSpan children :: rest ∧
      inside = ⟨children, closeSpan.startByte⟩ ∧ after = ⟨rest, eof⟩ := by
  cases trees with
  | nil => contradiction
  | cons tree rest =>
    cases tree with
    | leaf => contradiction
    | group delim start stop children =>
      cases delim <;> try contradiction
      cases h
      exact ⟨_, _, rfl, rfl, rfl⟩

private theorem groupParen_none {trees : List TokenTree} {eof : Nat} :
    groupTokens .paren ⟨trees, eof⟩ = none ↔ ¬ PatternFieldsStart trees := by
  constructor
  · intro missing starts
    cases starts
    contradiction
  · intro missing
    cases found : groupTokens .paren ⟨trees, eof⟩ with
    | none => rfl
    | some result =>
      obtain ⟨_, _, _, _⟩ := result
      obtain ⟨_, _, rfl, _, _⟩ := groupParen_some found
      exact (missing .paren).elim

private abbrev fieldList (parse : Cursor → Except Diagnostic (Parsed Pattern)) :=
  commaList (·.trees.isEmpty) "," (withFollowingComma parse)

private theorem fields_sound {parse : Cursor → Except Diagnostic (Parsed Pattern)}
    (fieldSound : ∀ {trees eof field after}, parse ⟨trees, eof⟩ = .ok (field, after) →
      PatternPrefix trees field after.trees ∧ after.eofByte = eof)
    {fuel eof : Nat} {trees : List TokenTree} {fields : List (Pattern × Option Span)} {after : Cursor}
    (h : fieldList parse fuel ⟨trees, eof⟩ = .ok (fields, after)) :
    PatternFields trees fields ∧ after = ⟨[], eof⟩ := by
  induction fuel generalizing trees fields after with
  | zero => contradiction
  | succ fuel ih =>
    cases trees with
    | nil =>
      simp [fieldList, commaList, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.empty, rfl⟩
    | cons first trees =>
      simp only [fieldList, commaList, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      cases parsed : parse ⟨first :: trees, eof⟩ with
      | error => simp [withFollowingComma, parsed, bind, Except.bind] at h
      | ok item =>
        obtain ⟨field, ⟨suffix, endByte⟩⟩ := item
        obtain ⟨derives, endEq⟩ := fieldSound parsed
        change endByte = eof at endEq
        subst endByte
        cases suffix with
        | nil =>
          simp [withFollowingComma, parsed, punct, bind, Except.bind, pure, Except.pure] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨.last derives, rfl⟩
        | cons next suffix =>
          cases comma : punct ',' ⟨next :: suffix, eof⟩ with
          | none =>
            simp [withFollowingComma, parsed, comma, require, bind, Except.bind, pure, Except.pure] at h
          | some result =>
            obtain ⟨span, afterComma⟩ := result
            obtain ⟨spacing, remaining, shape, rfl⟩ := punct_some comma
            simp only [withFollowingComma, parsed, comma, Option.map_some, require, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
            cases later : fieldList parse fuel ⟨remaining, eof⟩ with
            | error =>
              unfold fieldList at later
              simp [later] at h
            | ok tailResult =>
              obtain ⟨tail, final⟩ := tailResult
              obtain ⟨tailDerives, endCursor⟩ := ih later
              unfold fieldList at later
              simp [later] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨.comma (shape ▸ derives) tailDerives, endCursor⟩

private theorem fields_complete {parse : Cursor → Except Diagnostic (Parsed Pattern)}
    {patternFuel : Nat}
    (fieldComplete : ∀ {trees field rest} (eof : Nat), PatternPrefix trees field rest →
      patternWeight field ≤ patternFuel → parse ⟨trees, eof⟩ = .ok (field, ⟨rest, eof⟩))
    {fuel eof : Nat} {trees : List TokenTree} {fields : List (Pattern × Option Span)}
    (h : PatternFields trees fields) (enoughList : patternListWeight (fields.map Prod.fst) < fuel)
    (enoughPattern : patternListWeight (fields.map Prod.fst) ≤ patternFuel) :
    fieldList parse fuel ⟨trees, eof⟩ = .ok (fields, ⟨[], eof⟩) := by
  induction fuel generalizing trees fields with
  | zero => omega
  | succ fuel ih =>
    cases h with
    | empty => simp [fieldList, commaList, pure, Except.pure]
    | last head =>
      have nonempty : trees.isEmpty = false := by cases head <;> rfl
      simp only [List.map_cons, List.map_nil, patternListWeight] at enoughPattern
      have parsed := fieldComplete eof head (by omega)
      simp [fieldList, commaList, nonempty, withFollowingComma, parsed, punct,
        bind, Except.bind, pure, Except.pure]
    | comma head tail =>
      have nonempty : trees.isEmpty = false := by cases head <;> rfl
      simp only [List.map_cons, patternListWeight] at enoughList enoughPattern
      have parsed := fieldComplete eof head (by omega)
      have later := ih tail (by omega) (by omega)
      unfold fieldList at later
      simp [fieldList, commaList, nonempty, withFollowingComma, parsed, punct, require, later,
        bind, Except.bind, pure, Except.pure]

private theorem parsePattern_sound {fuel eof : Nat} {trees : List TokenTree} {pat : Pattern}
    {after : Cursor} (h : parsePattern fuel ⟨trees, eof⟩ = .ok (pat, after)) :
    PatternPrefix trees pat after.trees ∧ after.eofByte = eof := by
  induction fuel generalizing eof trees pat after with
  | zero => contradiction
  | succ fuel ih =>
    rw [parsePattern] at h
    cases wildcard : word "_" ⟨trees, eof⟩ with
    | some result =>
      obtain ⟨span, cursor⟩ := result
      obtain ⟨rest, rfl, rfl⟩ := word_some wildcard
      simp [wildcard, pure, Except.pure] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.wildcard, rfl⟩
    | none =>
      simp only [wildcard] at h
      cases mutable : word "mut" ⟨trees, eof⟩ with
      | some result =>
        obtain ⟨span, cursor⟩ := result
        obtain ⟨start, rfl, rfl⟩ := word_some mutable
        simp only [mutable] at h
        cases named : identifier ⟨start, eof⟩ with
        | error => simp [named, bind, Except.bind] at h
        | ok nameResult =>
          obtain ⟨name, cursor⟩ := nameResult
          obtain ⟨nameSpan, spelling, rest, rfl, rfl, valid⟩ := identifier_sound named
          cases clear : checkPatternPath ⟨rest, eof⟩ with
          | error => simp [named, clear, bind, Except.bind] at h
          | ok checked =>
            cases checked
            simp [named, clear, bind, Except.bind, pure, Except.pure] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨.mutIdent valid (checkPatternPath_iff.mp clear), rfl⟩
      | none =>
        simp only [mutable] at h
        cases initial : checkPatternPath ⟨trees, eof⟩ with
        | error => simp [initial, bind, Except.bind] at h
        | ok checked =>
          cases checked
          simp only [initial, bind, Except.bind] at h
          cases named : identifier ⟨trees, eof⟩ with
          | error => simp [named] at h
          | ok result =>
            obtain ⟨name, cursor⟩ := result
            obtain ⟨span, spelling, rest, rfl, rfl, valid⟩ := identifier_sound named
            simp only [named] at h
            cases clear : checkPatternPath ⟨rest, eof⟩ with
            | error => simp [clear] at h
            | ok checked =>
              cases checked
              simp only [clear] at h
              cases paren : groupTokens .paren ⟨rest, eof⟩ with
              | none =>
                simp [paren, pure, Except.pure] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨.ident valid (checkPatternPath_iff.mp clear) (groupParen_none.mp paren), rfl⟩
              | some groupResult =>
                obtain ⟨openSpan, closeSpan, inside, trailing⟩ := groupResult
                obtain ⟨children, suffix, rfl, rfl, rfl⟩ := groupParen_some paren
                simp only [paren, groupList] at h
                cases parsed : fieldList (parsePattern fuel) fuel ⟨children, closeSpan.startByte⟩ with
                | error =>
                  unfold fieldList at parsed
                  simp [parsed, Except.map] at h
                | ok fieldsResult =>
                  obtain ⟨fields, endCursor⟩ := fieldsResult
                  obtain ⟨derives, _⟩ := fields_sound (fun h => ih h) parsed
                  unfold fieldList at parsed
                  simp [parsed, Except.map, pure, Except.pure] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨.tupleStruct valid derives, rfl⟩

private theorem parsePattern_complete {fuel eof : Nat} {trees rest : List TokenTree} {pat : Pattern}
    (h : PatternPrefix trees pat rest) (enough : patternWeight pat ≤ fuel) :
    parsePattern fuel ⟨trees, eof⟩ = .ok (pat, ⟨rest, eof⟩) := by
  induction fuel generalizing eof trees rest pat with
  | zero =>
    cases h <;> simp [patternWeight] at enough
  | succ fuel ih =>
    rw [parsePattern]
    cases h with
    | wildcard => simp [word, pure, Except.pure]
    | ident valid clear noParen =>
      obtain ⟨noWildcard, noMut⟩ := patternIdentWords valid
      simp [word, noWildcard, noMut, checkPatternPath_word,
        identifier_complete valid, checkPatternPath_iff.mpr clear, groupParen_none.mpr noParen,
        bind, Except.bind, pure, Except.pure]
    | mutIdent valid clear =>
      simp [word, identifier_complete valid, checkPatternPath_iff.mpr clear,
        bind, Except.bind, pure, Except.pure]
    | @tupleStruct _ _ closeSpan _ _ _ _ _ valid fields =>
      obtain ⟨noWildcard, noMut⟩ := patternIdentWords valid
      simp only [patternWeight] at enough
      have parsed := fields_complete (fun eof h bound => ih (eof := eof) h bound)
        fields (eof := closeSpan.startByte) (fuel := fuel) (by omega) (by omega)
      unfold fieldList at parsed
      simp [word, noWildcard, noMut, checkPatternPath_word, checkPatternPath_group,
        identifier_complete valid, groupTokens, groupList, parsed, Except.map, bind, Except.bind,
        pure, Except.pure]

public theorem patternPrefixWithFuel_sound {fuel eof : Nat} {trees rest : List TokenTree}
    {pat : Pattern} (h : patternPrefixWithFuel fuel eof trees = .ok (pat, rest)) :
    PatternPrefix trees pat rest := by
  unfold patternPrefixWithFuel at h
  cases parsed : parsePattern fuel ⟨trees, eof⟩ with
  | error => simp [parsed, bind, Except.bind] at h
  | ok result =>
    obtain ⟨found, after⟩ := result
    simp [parsed, bind, Except.bind, pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (parsePattern_sound parsed).1

public theorem patternPrefixWithFuel_complete {fuel eof : Nat} {trees rest : List TokenTree}
    {pat : Pattern} (h : PatternPrefix trees pat rest) (enough : patternWeight pat ≤ fuel) :
    patternPrefixWithFuel fuel eof trees = .ok (pat, rest) := by
  simp [patternPrefixWithFuel, parsePattern_complete h (eof := eof) enough, bind, Except.bind,
    pure, Except.pure]

public theorem patternPrefix_sound {eof : Nat} {trees rest : List TokenTree} {pat : Pattern}
    (h : patternPrefix eof trees = .ok (pat, rest)) : PatternPrefix trees pat rest :=
  patternPrefixWithFuel_sound h

public theorem patternPrefix_complete {eof : Nat} {trees rest : List TokenTree} {pat : Pattern}
    (h : PatternPrefix trees pat rest) (enough : patternWeight pat ≤ 8 * eof + 16) :
    patternPrefix eof trees = .ok (pat, rest) :=
  patternPrefixWithFuel_complete h enough

public theorem forPatternHeadPrefix_sound {fuel eof : Nat} {trees rest : List TokenTree}
    {pat : Pattern} {inSpan : Span}
    (h : forPatternHeadPrefix fuel eof trees = .ok ((pat, inSpan), rest)) :
    ForPatternHead trees pat inSpan rest := by
  unfold forPatternHeadPrefix forPatternHead at h
  cases parsed : parsePattern fuel ⟨trees, eof⟩ with
  | error => simp [parsed, bind, Except.bind] at h
  | ok result =>
    obtain ⟨found, ⟨suffix, endByte⟩⟩ := result
    obtain ⟨pattern, endEq⟩ := parsePattern_sound parsed
    change endByte = eof at endEq
    subst endByte
    cases keyword : word "in" ⟨suffix, eof⟩ with
    | none => simp [parsed, keyword, require, bind, Except.bind] at h
    | some position =>
      obtain ⟨span, after⟩ := position
      obtain ⟨trailing, rfl, rfl⟩ := word_some keyword
      simp [parsed, keyword, require, bind, Except.bind, pure, Except.pure] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact .head pattern

public theorem forPatternHeadPrefix_complete {fuel eof : Nat} {trees rest : List TokenTree}
    {pat : Pattern} {inSpan : Span} (h : ForPatternHead trees pat inSpan rest)
    (enough : patternWeight pat ≤ fuel) :
    forPatternHeadPrefix fuel eof trees = .ok ((pat, inSpan), rest) := by
  cases h with
  | head parsed =>
    simp [forPatternHeadPrefix, forPatternHead, parsePattern_complete parsed (eof := eof) enough,
      word, require, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Rust.Grammar
