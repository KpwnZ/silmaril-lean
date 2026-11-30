module

public import Silmaril.Languages.Rust.Grammar.SimplePath.Defs
import all Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Grammar.Rules

public section

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

private theorem pathWord_iff {spelling : String} :
    isPathSegment spelling = true ↔ SimplePathWord spelling := by
  constructor
  · unfold isPathSegment
    split
    · rename_i name rawWord
      intro h
      have allowed : name ≠ "" ∧ name ≠ "_" ∧ isForbiddenRawIdent name = false := by
        simpa [and_assoc] using h
      exact .raw rawWord allowed.1 allowed.2.1 allowed.2.2
    · rename_i plainWord
      intro h
      have allowed : spelling ∈ ["crate", "self", "super"] ∨
          (spelling ≠ "" ∧ spelling ≠ "_" ∧ isRust2024Reserved spelling = false) := by
        simpa [and_assoc] using h
      rcases allowed with keyword | ⟨nonempty, nonWildcard, unreserved⟩
      · exact .keyword keyword
      · exact .plain plainWord nonempty nonWildcard unreserved
  · rintro (⟨keyword⟩ | ⟨plainWord, nonempty, nonWildcard, unreserved⟩ |
      ⟨rawWord, nonempty, nonWildcard, allowed⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at keyword
      rcases keyword with rfl | rfl | rfl <;> rfl
    · simp [isPathSegment, plainWord, nonempty, nonWildcard, unreserved]
    · simp [isPathSegment, rawWord, nonempty, nonWildcard, allowed]

private theorem pathSegment_sound {description : String} {tree : TokenTree}
    {segment : SimplePathSegment} (h : pathSegment description tree = .ok segment) :
    tree = .leaf segment.span (.word segment.spelling) ∧ SimplePathWord segment.spelling := by
  unfold pathSegment at h
  split at h
  · split at h
    · cases h
      exact ⟨rfl, pathWord_iff.mp ‹_›⟩
    · contradiction
  · contradiction

private theorem separator_of_pair {left right : TokenTree} {span : Span} {rest : List TokenTree}
    (h : pathSeparatorSpan left right = some span) :
    SimplePathSeparator (left :: right :: rest) span rest := by
  unfold pathSeparatorSpan at h
  split at h
  · cases h
    exact .colons
  · contradiction

private theorem splitSeparator_iff {trees rest : List TokenTree} {span : Span} :
    splitSimplePathSeparator trees = some (span, rest) ↔ SimplePathSeparator trees span rest := by
  constructor
  · cases trees with
    | nil => simp [splitSimplePathSeparator]
    | cons left trees =>
      cases trees with
      | nil => simp [splitSimplePathSeparator]
      | cons right trees =>
        simp only [splitSimplePathSeparator, Option.map_eq_some_iff, Prod.mk.injEq]
        rintro ⟨found, pair, rfl, rfl⟩
        exact separator_of_pair pair
  · intro separator
    cases separator
    rfl

private theorem splitSeparator_none {trees : List TokenTree} :
    splitSimplePathSeparator trees = none ↔ ¬ ∃ span rest, SimplePathSeparator trees span rest := by
  constructor
  · rintro missing ⟨span, rest, separator⟩
    rw [splitSeparator_iff.mpr separator] at missing
    contradiction
  · intro missing
    cases splitResult : splitSimplePathSeparator trees with
    | none => rfl
    | some result =>
      obtain ⟨span, rest⟩ := result
      exact (missing ⟨span, rest, splitSeparator_iff.mp splitResult⟩).elim

private theorem root_iff {trees rest : List TokenTree} {leading : Option Span} :
    (match splitSimplePathSeparator trees with
      | some (span, suffix) => (some span, suffix)
      | none => (none, trees)) = (leading, rest) ↔ SimplePathRoot trees leading rest := by
  constructor
  · intro h
    cases splitResult : splitSimplePathSeparator trees with
    | none =>
      simp only [splitResult, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .omitted (splitSeparator_none.mp splitResult)
    | some result =>
      obtain ⟨span, suffix⟩ := result
      simp only [splitResult, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .rooted (splitSeparator_iff.mp splitResult)
  · rintro (⟨missing⟩ | ⟨separator⟩)
    · rw [splitSeparator_none.mpr missing]
    · rw [splitSeparator_iff.mpr separator]

private theorem pathTail_sound {eofByte : Nat} {description : String}
    {trees rest : List TokenTree} {steps : List SimplePathStep}
    (h : pathTail eofByte description (fun _ => false) trees = .ok (steps, rest)) :
    SimplePathTail trees steps rest := by
  fun_induction pathTail eofByte description (fun _ => false) trees generalizing steps rest with
  | case1 => contradiction
  | case2 left right separatorSpan separator tree afterSegment _ ih =>
    cases segmentResult : pathSegment description tree with
    | error => simp [segmentResult, bind, Except.bind] at h
    | ok segment =>
      cases tailResult : pathTail eofByte description (fun _ => false) afterSegment with
      | error => simp [segmentResult, tailResult, bind, Except.bind] at h
      | ok result =>
        obtain ⟨tail, suffix⟩ := result
        simp [segmentResult, tailResult, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, word⟩ := pathSegment_sound segmentResult
        exact .step (separator_of_pair separator) word (ih tailResult)
  | case3 => contradiction
  | case4 left right suffix noPair =>
    simp [pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    apply SimplePathTail.stop
    exact splitSeparator_none.mp (by
      simp [splitSimplePathSeparator, Option.eq_none_iff_forall_ne_some.mpr noPair])
  | case5 trees tooShort =>
    cases h
    apply SimplePathTail.stop
    rintro ⟨span, rest, separator⟩
    cases separator
    exact tooShort _ _ _ rfl

private theorem pathTail_complete {eofByte : Nat} {description : String}
    {trees rest : List TokenTree} {steps : List SimplePathStep} (h : SimplePathTail trees steps rest) :
    pathTail eofByte description (fun _ => false) trees = .ok (steps, rest) := by
  induction h with
  | stop missing =>
    rename_i trees
    cases trees with
    | nil => rfl
    | cons left trees =>
      cases trees with
      | nil => rfl
      | cons right rest =>
        cases pair : pathSeparatorSpan left right with
        | none => simp [pathTail, pair, pure, Except.pure]
        | some span => exact (missing ⟨span, rest, separator_of_pair pair⟩).elim
  | step separator word _ ih =>
    cases separator
    simp [pathTail, pathSeparatorSpan, pathSegment, pathWord_iff.mpr word, ih,
      bind, Except.bind, pure, Except.pure]

theorem parseSimplePathPrefix_sound {eofByte : Nat} {description : String}
    {trees rest : List TokenTree} {path : SimplePath}
    (h : parseSimplePathPrefix eofByte trees description = .ok (path, rest)) :
    SimplePathPrefix trees path rest := by
  unfold parseSimplePathPrefix parseSimplePathPrefixBefore at h
  split at h
  rename_i leading afterRoot rootResult
  have writtenRoot := root_iff.mp rootResult
  cases afterRoot with
  | nil => contradiction
  | cons tree afterHead =>
    cases headResult : pathSegment description tree with
    | error => simp [headResult, bind, Except.bind] at h
    | ok head =>
      cases tailResult : pathTail eofByte description (fun _ => false) afterHead with
      | error => simp [headResult, tailResult, bind, Except.bind] at h
      | ok result =>
        obtain ⟨steps, suffix⟩ := result
        simp [headResult, tailResult, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, writtenHead⟩ := pathSegment_sound headResult
        exact .path writtenRoot writtenHead (pathTail_sound tailResult)

theorem parseSimplePathPrefix_complete {eofByte : Nat} {description : String}
    {trees rest : List TokenTree} {path : SimplePath} (h : SimplePathPrefix trees path rest) :
    parseSimplePathPrefix eofByte trees description = .ok (path, rest) := by
  cases h with
  | path writtenRoot writtenHead tail =>
    unfold parseSimplePathPrefix parseSimplePathPrefixBefore
    split
    rename_i leading suffix rootResult
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((root_iff.mpr writtenRoot).symm.trans rootResult)
    simp [pathSegment, pathWord_iff.mpr writtenHead, pathTail_complete tail,
      bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Rust.Grammar
