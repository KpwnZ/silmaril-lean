module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Proofs.Languages.Rust.Grammar.Pattern
import all Silmaril.Proofs.Languages.Rust.Grammar.FnTypeParams
import all Silmaril.Proofs.Languages.Rust.Grammar.SimplePath

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser

private theorem colon_sound {trees : List TokenTree} {eof : Nat} {span : Span} {after : Cursor}
    (h : colon ⟨trees, eof⟩ = some (span, after)) :
    ∃ rest, LetColon trees span rest ∧ after = ⟨rest, eof⟩ := by
  unfold colon at h
  split at h
  · contradiction
  · rename_i notJoint
    have noSep : splitSimplePathSeparator trees = none := by
      cases split : splitSimplePathSeparator trees with
      | none => rfl
      | some pair => simp [colonColon, split] at notJoint
    obtain ⟨spacing, rest, rfl, rfl⟩ := punct_some h
    exact ⟨rest, .colon (splitSeparator_none.mp noSep), rfl⟩

private theorem colon_complete {trees rest : List TokenTree} {span : Span} (eof : Nat)
    (h : LetColon trees span rest) : colon ⟨trees, eof⟩ = some (span, ⟨rest, eof⟩) := by
  cases h with
  | colon noSep => simp [colon, colonColon, splitSeparator_none.mpr noSep, punct]

private theorem jointPair_shape {a b : Char} {trees : List TokenTree} {eof : Nat} {span : Span}
    {after : Cursor} (h : jointPair a b ⟨trees, eof⟩ = some (span, after)) :
    ∃ left right spacing rest,
      trees = .leaf left (.punct a .joint) :: .leaf right (.punct b spacing) :: rest := by
  unfold jointPair at h
  split at h
  · split at h
    · rename_i same
      simp at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨_, _, _, _, by assumption⟩
    · contradiction
  · contradiction

private theorem notFused_iff {trees : List TokenTree} {eof : Nat} :
    ((jointPair '=' '=' ⟨trees, eof⟩).isSome || (jointPair '=' '>' ⟨trees, eof⟩).isSome) = false ↔
      ¬ LetFusedEquals trees := by
  constructor
  · intro clear fused
    cases fused <;> simp [jointPair] at clear
  · intro clear
    cases eqEq : jointPair '=' '=' ⟨trees, eof⟩ with
    | some pair =>
      obtain ⟨span, after⟩ := pair
      obtain ⟨_, _, _, _, rfl⟩ := jointPair_shape eqEq
      exact (clear .eqEq).elim
    | none =>
      cases arrow : jointPair '=' '>' ⟨trees, eof⟩ with
      | none => rfl
      | some pair =>
        obtain ⟨span, after⟩ := pair
        obtain ⟨_, _, _, _, rfl⟩ := jointPair_shape arrow
        exact (clear .arrow).elim

private theorem equals_sound {trees : List TokenTree} {eof : Nat} {span : Span} {after : Cursor}
    (h : equals ⟨trees, eof⟩ = some (span, after)) :
    ∃ rest, LetEquals trees span rest ∧ after = ⟨rest, eof⟩ := by
  unfold equals at h
  split at h
  · contradiction
  · rename_i noFused
    obtain ⟨spacing, rest, rfl, rfl⟩ := punct_some h
    exact ⟨rest, .equals (notFused_iff.mp (by simpa using noFused)), rfl⟩

private theorem equals_complete {trees rest : List TokenTree} {span : Span} (eof : Nat)
    (h : LetEquals trees span rest) : equals ⟨trees, eof⟩ = some (span, ⟨rest, eof⟩) := by
  cases h with
  | equals unfused => simp [equals, notFused_iff.mpr unfused, punct]

private abbrev TypeStep (fuel eof : Nat) (trees : List TokenTree) (ty : Ty)
    (rest : List TokenTree) (endByte : Nat) : Prop :=
  localLetTypePrefix fuel eof trees = .ok (ty, rest, endByte)

private theorem annotation_sound {fuel eof : Nat} {named : Option Binder} {trees : List TokenTree}
    {annotation : Option Ty} {after : Cursor}
    (h : localLetAnnotation fuel named ⟨trees, eof⟩ = .ok (annotation, after)) :
    LetAnnotation (TypeStep fuel eof) eof trees annotation after.trees after.eofByte ∧
      (named = none → annotation = none) := by
  unfold localLetAnnotation at h
  cases opening : colon ⟨trees, eof⟩ with
  | none =>
    simp [opening, pure, Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.omitted ?_, fun _ => rfl⟩
    rintro ⟨span, rest, written⟩
    rw [colon_complete eof written] at opening
    contradiction
  | some result =>
    obtain ⟨span, cursor⟩ := result
    obtain ⟨typeInput, colonToken, rfl⟩ := colon_sound opening
    cases named with
    | none => simp [opening, bind, Except.bind, throw] at h
    | some binder =>
      cases found : parseTy fuel ⟨typeInput, eof⟩ with
      | error => simp [opening, found, Except.map] at h
      | ok result =>
        obtain ⟨ty, rest⟩ := result
        simp [opening, found, Except.map] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.written colonToken (by
          simp [TypeStep, localLetTypePrefix, found, bind, Except.bind, pure, Except.pure]), by simp⟩

private theorem typeStep_complete {fuel eof endByte : Nat} {trees rest : List TokenTree} {ty : Ty}
    (h : TypeStep fuel eof trees ty rest endByte) :
    parseTy fuel ⟨trees, eof⟩ = .ok (ty, ⟨rest, endByte⟩) := by
  cases result : parseTy fuel ⟨trees, eof⟩ with
  | error => simp [TypeStep, localLetTypePrefix, result, bind, Except.bind] at h
  | ok value =>
    obtain ⟨ty', ⟨rest', end'⟩⟩ := value
    simp [TypeStep, localLetTypePrefix, result, bind, Except.bind, pure, Except.pure] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

private theorem annotation_complete {fuel eof endByte : Nat} {named : Option Binder}
    {trees rest : List TokenTree} {annotation : Option Ty}
    (h : LetAnnotation (TypeStep fuel eof) eof trees annotation rest endByte)
    (admissible : named = none → annotation = none) :
    localLetAnnotation fuel named ⟨trees, eof⟩ = .ok (annotation, ⟨rest, endByte⟩) := by
  cases h with
  | omitted noColon =>
    have missing : colon ⟨trees, eof⟩ = none := by
      cases opening : colon ⟨trees, eof⟩ with
      | none => rfl
      | some result =>
        obtain ⟨span, after⟩ := result
        obtain ⟨rest, written, _⟩ := colon_sound opening
        exact (noColon ⟨span, rest, written⟩).elim
    simp [localLetAnnotation, missing, pure, Except.pure]
  | written written parsed =>
    cases named with
    | none => cases admissible rfl
    | some binder =>
      simp [localLetAnnotation, colon_complete eof written, typeStep_complete parsed,
        Except.map]

private theorem ast_sound {letSpan equalsSpan semiSpan : Span} {init : Expr} {pat : Pattern}
    {annotation : Option Ty} (admissible : localLetBinder pat = none → annotation = none) :
    InitializedLetAST letSpan equalsSpan semiSpan init pat annotation
      (match localLetBinder pat with
       | some binder => Stmt.letBind ⟨letSpan.startByte, semiSpan.endByte⟩ binder annotation init
       | none => Stmt.letPattern ⟨letSpan.startByte, semiSpan.endByte⟩ letSpan pat equalsSpan init semiSpan) := by
  cases pat with
  | ident => exact .named (.ident _)
  | mutIdent => exact .named (.mutIdent _ _)
  | wildcard => cases admissible rfl; exact .wildcard
  | tupleStruct => cases admissible rfl; exact .tupleStruct

private theorem ast_complete {letSpan equalsSpan semiSpan : Span} {init : Expr} {pat : Pattern}
    {annotation : Option Ty} {stmt : Stmt}
    (h : InitializedLetAST letSpan equalsSpan semiSpan init pat annotation stmt) :
    (localLetBinder pat = none → annotation = none) ∧
      (match localLetBinder pat with
       | some binder => Stmt.letBind ⟨letSpan.startByte, semiSpan.endByte⟩ binder annotation init
       | none => Stmt.letPattern ⟨letSpan.startByte, semiSpan.endByte⟩ letSpan pat equalsSpan init semiSpan) =
        stmt := by
  cases h with
  | named binding => cases binding <;> simp [localLetBinder, Pattern.span]
  | wildcard | tupleStruct => exact ⟨fun _ => rfl, rfl⟩

public theorem initializedLetPrefix_sound {fuel eof : Nat} {trees rest : List TokenTree} {stmt : Stmt}
    (h : initializedLetPrefix fuel eof trees = .ok (stmt, rest)) :
    ∃ pat, ProductionInitializedLet fuel eof trees pat stmt rest := by
  unfold initializedLetPrefix at h
  cases keyword : word "let" ⟨trees, eof⟩ with
  | none => simp [keyword, require, bind, Except.bind] at h
  | some first =>
    obtain ⟨letSpan, first⟩ := first
    obtain ⟨patInput, rfl, rfl⟩ := word_some keyword
    simp only [keyword, require, bind, Except.bind] at h
    unfold initializedLet at h
    cases patParsed : parsePattern fuel ⟨patInput, eof⟩ with
    | error => simp [patParsed, bind, Except.bind] at h
    | ok patResult =>
      obtain ⟨pat, ⟨patRest, patEof⟩⟩ := patResult
      obtain ⟨patternDerives, endEq⟩ := parsePattern_sound patParsed
      change patEof = eof at endEq
      subst patEof
      simp only [patParsed, bind, Except.bind] at h
      cases annotated : localLetAnnotation fuel (localLetBinder pat) ⟨patRest, eof⟩ with
      | error => simp [annotated] at h
      | ok typeResult =>
        obtain ⟨annotation, ⟨typeRest, initEof⟩⟩ := typeResult
        obtain ⟨annotationDerives, admissible⟩ := annotation_sound annotated
        simp only [annotated] at h
        cases eq : equals ⟨typeRest, initEof⟩ with
        | none => simp [eq, require] at h
        | some eqResult =>
          obtain ⟨equalsSpan, initCursor⟩ := eqResult
          obtain ⟨initInput, equalToken, rfl⟩ := equals_sound eq
          simp only [eq, require] at h
          cases initializer : parseExpr fuel .expr ⟨initInput, initEof⟩ with
          | error => simp [initializer] at h
          | ok initResult =>
            obtain ⟨init, ⟨initRest, initEnd⟩⟩ := initResult
            simp only [initializer] at h
            cases semi : punct ';' ⟨initRest, initEnd⟩ with
            | none => simp [requirePunct, require, semi] at h
            | some semiResult =>
              obtain ⟨semiSpan, final⟩ := semiResult
              obtain ⟨semiSpacing, tail, rfl, rfl⟩ := punct_some semi
              simp [requirePunct, require, semi, pure, Except.pure] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨pat, .statement (semiSpacing := semiSpacing) patternDerives annotationDerives
                equalToken ?_ (ast_sound admissible)⟩
              simp [localLetInitPrefix, initializer, bind, Except.bind, pure, Except.pure]

public theorem initializedLetPrefix_complete {fuel eof : Nat} {trees rest : List TokenTree}
    {pat : Pattern} {stmt : Stmt} (h : ProductionInitializedLet fuel eof trees pat stmt rest)
    (enough : patternWeight pat ≤ fuel) : initializedLetPrefix fuel eof trees = .ok (stmt, rest) := by
  cases h with
  | @statement patternInput afterPattern afterAnnotation initInput rest letSpan equalsSpan semiSpan
      semiSpacing pat annotation init stmt initEof pattern annotationPrefix equalToken initializer ast =>
    obtain ⟨admissible, buildAST⟩ := ast_complete ast
    have patParsed := parsePattern_complete pattern (eof := eof) enough
    have annotated := annotation_complete annotationPrefix admissible
    have equalParsed := equals_complete initEof equalToken
    cases begun : parseExpr fuel .expr ⟨initInput, initEof⟩ with
    | error =>
      simp [localLetInitPrefix, begun, bind, Except.bind] at initializer
    | ok result =>
      obtain ⟨expression, ⟨suffix, endByte⟩⟩ := result
      simp [localLetInitPrefix, begun, bind, Except.bind, pure, Except.pure] at initializer
      obtain ⟨rfl, rfl⟩ := initializer
      simp [initializedLetPrefix, initializedLet, word, require, patParsed, annotated, equalParsed,
        begun, requirePunct, punct, bind, Except.bind, pure, Except.pure]
      exact buildAST

end Silmaril.Proofs.Languages.Rust.Grammar
