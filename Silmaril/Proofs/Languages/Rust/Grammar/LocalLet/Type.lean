module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Type.Defs
import Silmaril.Languages.Rust.Grammar.LocalLet.Thms
import Silmaril.Languages.Rust.Grammar.Pattern.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Proofs.Languages.Rust.Grammar.FnTypeParams
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalLet

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser

private theorem identNotKeyword {span : Span} {spelling : String} {name : Ident}
    (h : FnTypeParamIdent span spelling name) : pathKeyword spelling = none := by
  unfold pathKeyword
  split <;> first | rfl | cases h <;> simp [isRust2024Reserved, rawIdentText] at *

private theorem namedTypeStep {span : Span} {spelling : String} {name : Ident}
    {rest initInput : List TokenTree} {eqSpan : Span}
    (h : FnTypeParamIdent span spelling name) (stop : LetEquals rest eqSpan initInput)
    (fuel eof : Nat) :
    parseTy (fuel + 1) ⟨.leaf span (.word spelling) :: rest, eof⟩ =
      .ok (.path span name [], ⟨rest, eof⟩) := by
  have ident := identifier_complete h eof rest
  have keyword := identNotKeyword h
  have nameSpan : name.span = span := by cases h <;> rfl
  cases stop
  rename_i spacing _
  have boundary : colonColon ⟨.leaf eqSpan (.punct '=' spacing) :: initInput, eof⟩ = none := by
    cases initInput <;> simp [colonColon, splitSimplePathSeparator, pathSeparatorSpan]
  have segment : Parser.pathSegment (parseTy fuel) fuel .ty
        ⟨.leaf span (.word spelling) :: .leaf eqSpan (.punct '=' spacing) :: initInput, eof⟩ =
      .ok (⟨.ident name, none⟩, ⟨.leaf eqSpan (.punct '=' spacing) :: initInput, eof⟩) := by
    simp [Parser.pathSegment, pathName, keyword, punct, ident, boundary, group, groupTokens,
      bind, Except.bind, pure, Except.pure, Except.map]
  rw [parseTy]
  simp only [punct, groupTokens, Option.isSome_none, Bool.false_eq_true, ite_false]
  unfold parsePath
  simp only [colonColon, splitSimplePathSeparator, pathSeparatorSpan, Option.map_none]
  have typeContext : (PathContext.ty == PathContext.expr) = false := rfl
  simp only [typeContext, Bool.false_and, segment, bind, Except.bind]
  rw [pathSteps]
  simp [boundary, pathAs, identSegment, segmentEnd, PathName.span, nameSpan, pure, Except.pure]
  rfl

private theorem noRefQualifier {input rest : List TokenTree} {ty : Ty} {depth : Nat}
    (h : LetTypePrefix input ty rest depth) (eof : Nat) :
    punct '\'' ⟨input, eof⟩ = none ∧ mutability ⟨input, eof⟩ = (.immutable, ⟨input, eof⟩) := by
  cases h with
  | @named _ _ spelling _ _ _ ident _ =>
    have notMut : spelling ≠ "mut" := by
      intro same
      subst spelling
      cases ident <;> simp [isRust2024Reserved, rawIdentText] at *
    simp [punct, mutability, word, notMut]
  | unit | sharedRef | mutableRef => simp [punct, mutability, word]

private theorem mapOk_iff {α β : Type} {result : Except Diagnostic α} {expected : α}
    {bound : Prop} {build : α → β} {value : β}
    (spec : ∀ x, result = .ok x ↔ bound ∧ x = expected) :
    result.map build = .ok value ↔ bound ∧ value = build expected := by
  cases result with
  | error =>
    simp only [Except.map, reduceCtorEq, false_iff]
    rintro ⟨enough, _⟩
    have impossible := (spec expected).mpr ⟨enough, rfl⟩
    cases impossible
  | ok x =>
    obtain ⟨enough, rfl⟩ := (spec x).mp rfl
    simp [Except.map, enough, eq_comm]

private theorem referenceStep {input : List TokenTree} {amp : Span} {spacing : Spacing}
    {eof fuel : Nat} {mode : Mutability} {after : Cursor}
    (noLifetime : punct '\'' ⟨input, eof⟩ = none)
    (qualifier : mutability ⟨input, eof⟩ = (mode, after)) :
    parseTy (fuel + 1) ⟨.leaf amp (.punct '&' spacing) :: input, eof⟩ =
      (parseTy fuel after).map (fun (ty, rest) =>
        (.ref ⟨amp.startByte, ty.span.endByte⟩ none mode ty, rest)) := by
  have ampToken : punct '&' ⟨.leaf amp (.punct '&' spacing) :: input, eof⟩ =
      some (amp, ⟨input, eof⟩) := by simp [punct]
  rw [parseTy, ampToken]
  simp [noLifetime, qualifier, pure, Except.pure, bind, Except.bind, Except.map]

private theorem parseTy_iff {input rest : List TokenTree} {ty : Ty} {depth : Nat}
    (h : LetTypePrefix input ty rest depth) (fuel eof : Nat) {value : Ty × Cursor} :
    parseTy fuel ⟨input, eof⟩ = .ok value ↔ depth ≤ fuel ∧ value = (ty, ⟨rest, eof⟩) := by
  induction h generalizing fuel value with
  | unit =>
    cases fuel with
    | zero => simp [parseTy]
    | succ fuel =>
      rw [parseTy]
      simp [punct, groupTokens, pure, Except.pure, eq_comm]
  | named ident boundary =>
    cases fuel with
    | zero => simp [parseTy]
    | succ fuel => simp [namedTypeStep ident boundary fuel eof, eq_comm]
  | sharedRef inner ih =>
    cases fuel with
    | zero => simp [parseTy]
    | succ fuel =>
      obtain ⟨noLifetime, immutable⟩ := noRefQualifier inner eof
      rw [referenceStep noLifetime immutable, mapOk_iff (fun _ => ih fuel)]
      simp
  | mutableRef inner ih =>
    cases fuel with
    | zero => simp [parseTy]
    | succ fuel =>
      rw [referenceStep (by rfl) (by rfl), mapOk_iff (fun _ => ih fuel)]
      simp

public theorem localLetTypePrefix_iff {input rest rest' : List TokenTree} {ty ty' : Ty}
    {fuel eof endByte depth : Nat} (h : LetTypePrefix input ty rest depth) :
    localLetTypePrefix fuel eof input = .ok (ty', rest', endByte) ↔
      depth ≤ fuel ∧ ty' = ty ∧ rest' = rest ∧ endByte = eof := by
  have unfoldPrefix : localLetTypePrefix fuel eof input =
      (parseTy fuel ⟨input, eof⟩).map (fun (ty, rest) => (ty, rest.trees, rest.eofByte)) := by
    unfold localLetTypePrefix
    cases parseTy fuel ⟨input, eof⟩ <;> rfl
  rw [unfoldPrefix, mapOk_iff (fun _ => parseTy_iff h fuel eof)]
  simp

private theorem samePatternSuffix {trees left right : List TokenTree} {p q : Pattern}
    (h : PatternPrefix trees p left) (k : PatternPrefix trees q right) : left = right := by
  let fuel := max (patternWeight p) (patternWeight q)
  have hp := Silmaril.Languages.Rust.Grammar.patternPrefixWithFuel_complete
    (eofByte := 0) (fuel := fuel) h (Nat.le_max_left ..)
  have hq := Silmaril.Languages.Rust.Grammar.patternPrefixWithFuel_complete
    (eofByte := 0) (fuel := fuel) k (Nat.le_max_right ..)
  exact congrArg Prod.snd (Except.ok.inj (hp.symm.trans hq))

private theorem refineAnnotation {fuel eof endByte scopedEnd : Nat}
    {trees rest scopedRest : List TokenTree} {ty scopedTy : Option Ty}
    (scope : LetAnnotation (ScopedLetType eof (fun _ => True)) eof
      trees scopedTy scopedRest scopedEnd)
    (parsed : LetAnnotation (TypeStep fuel eof) eof trees ty rest endByte) :
    LetAnnotation (ScopedLetType eof (· ≤ fuel)) eof trees ty rest endByte := by
  cases scope with
  | omitted noColon =>
    cases parsed with
    | omitted => exact .omitted noColon
    | written start _ => exact (noColon ⟨_, _, start⟩).elim
  | written scopedColon typeSpec =>
    cases parsed with
    | omitted noColon => exact (noColon ⟨_, _, scopedColon⟩).elim
    | written prodColon typeStep =>
      have same := Option.some.inj ((colon_complete eof scopedColon).symm.trans
        (colon_complete eof prodColon))
      have sameInput := congrArg (fun x : Span × Cursor => x.2.trees) same
      dsimp at sameInput
      subst_vars
      obtain ⟨_, depth, derives, _⟩ := typeSpec
      obtain ⟨enough, rfl, rfl, rfl⟩ :=
        (localLetTypePrefix_iff derives).mp typeStep
      exact .written prodColon ⟨rfl, depth, derives, enough⟩

public theorem scopedInitializedLetPrefix_sound {fuel eof : Nat} {trees rest : List TokenTree}
    {stmt : Stmt} (scope : ScopedLocalLetHead eof trees)
    (parsed : initializedLetPrefix fuel eof trees = .ok (stmt, rest)) :
    ∃ pat, ScopedInitializedLet fuel eof trees pat stmt rest := by
  obtain ⟨pat, derives⟩ := Silmaril.Languages.Rust.Grammar.initializedLetPrefix_sound parsed
  cases derives with
  | statement pattern annotation equalToken init ast =>
    cases scope with
    | head scopedPattern scopedAnnotation =>
      have same := samePatternSuffix scopedPattern pattern
      rw [same] at scopedAnnotation
      exact ⟨pat, .statement pattern (refineAnnotation scopedAnnotation annotation)
        equalToken init ast⟩

public theorem scopedInitializedLetPrefix_complete {fuel eof : Nat} {trees rest : List TokenTree}
    {pat : Pattern} {stmt : Stmt} (derives : ScopedInitializedLet fuel eof trees pat stmt rest)
    (enough : patternWeight pat ≤ fuel) : initializedLetPrefix fuel eof trees = .ok (stmt, rest) := by
  apply Silmaril.Languages.Rust.Grammar.initializedLetPrefix_complete _ enough
  cases derives with
  | statement pattern annotation equalToken init ast =>
    refine .statement pattern ?_ equalToken init ast
    cases annotation with
    | omitted noColon => exact .omitted noColon
    | written start typeSpec =>
      obtain ⟨rfl, _, grammar, depthBound⟩ := typeSpec
      exact .written start ((localLetTypePrefix_iff grammar).mpr ⟨depthBound, rfl, rfl, rfl⟩)

end Silmaril.Proofs.Languages.Rust.Grammar
