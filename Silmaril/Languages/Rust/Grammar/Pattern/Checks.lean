module

meta import Lean.Elab.Tactic.Cbv
import Silmaril.Languages.Rust.Grammar.LocalLet.Thms
import Silmaril.Languages.Rust.Grammar.Pattern.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

/-! # Pattern and production consumer proof boundaries -/

namespace Silmaril.Languages.Rust.Grammar

private def token (start stop : Nat) (text : String) : TokenTree :=
  .leaf ⟨start, stop⟩ (.word text)

private def punctAt (start : Nat) (ch : Char) : TokenTree :=
  .leaf ⟨start, start + 1⟩ (.punct ch .alone)

private def fields : List TokenTree :=
  [token 7 10 "mut", token 11 15 "r#λ", punctAt 15 ',', token 17 18 "_", punctAt 18 ',']

private def tupleTokens : List TokenTree :=
  [token 0 6 "r#type", .group .paren ⟨6, 7⟩ ⟨19, 20⟩ fields]

private def tuplePattern : Pattern :=
  .tupleStruct ⟨⟨0, 6⟩, "type", true⟩ ⟨6, 7⟩
    [.mutIdent ⟨7, 10⟩ ⟨⟨11, 15⟩, "λ", true⟩, .wildcard ⟨17, 18⟩]
    [⟨15, 16⟩, ⟨18, 19⟩] ⟨19, 20⟩

private theorem tupleDerives (rest : List TokenTree) :
    PatternPrefix (tupleTokens ++ rest) tuplePattern rest := by
  refine .tupleStruct (.raw (by decide) (by decide) (by decide) (by decide))
    (.comma (.mutIdent (.raw (by decide) (by decide) (by decide) (by decide)) ?_)
      (.comma .wildcard .empty))
  intro excluded
  cases excluded with
  | separator split => cases split

-- The adequacy hypothesis is independent of the supplied sibling suffix.
example (suffix : List TokenTree) :
    Parser.patternPrefixWithFuel 6 0 (tupleTokens ++ suffix) = .ok (tuplePattern, suffix) :=
  patternPrefixWithFuel_complete (tupleDerives suffix) (by decide)

example (suffix : List TokenTree) :
    Parser.forPatternHeadPrefix 6 20 (tupleTokens ++ token 21 23 "in" :: suffix) =
      .ok ((tuplePattern, ⟨21, 23⟩), suffix) :=
  forPatternHeadPrefix_complete (.head (tupleDerives _)) (by decide)

-- The bare-name rule cannot leave any field group as the next sibling.
example {trees children suffix : List TokenTree} {name : Ident} {openSpan closeSpan : Span} :
    ¬ PatternPrefix trees (.ident name) (.group .paren openSpan closeSpan children :: suffix) := by
  intro derives
  cases derives with
  | ident _ _ noFields => exact noFields .paren

private def isError {α : Type} : Except Diagnostic α → Bool
  | .ok _ => false
  | .error _ => true

example : isError (Parser.patternPrefixWithFuel 0 20 tupleTokens) = true := by cbv
example : isError (Parser.patternPrefix 5 [token 0 1 "P", punctAt 1 ':', token 2 3 "Q"]) =
    false := by cbv
example : isError (Parser.patternPrefix 5 [
    token 0 1 "P", .leaf ⟨1, 2⟩ (.punct ':' .joint), punctAt 2 ':', token 3 4 "Q"]) =
    true := by cbv

private def letPrefix (source : String) : Except Diagnostic (Stmt × List TokenTree) := do
  let stream ← (lex source).bind group
  Parser.initializedLetPrefix 16 stream.eofByte stream.trees

example : letPrefix "let mut r#in:T=y; tail" =
    .ok (.letBind ⟨0, 17⟩ ⟨⟨4, 12⟩, ⟨⟨8, 12⟩, "in", true⟩, .mutable⟩
      (some (.path ⟨13, 14⟩ ⟨⟨13, 14⟩, "T", false⟩ []))
      (.path ⟨15, 16⟩ ⟨⟨15, 16⟩, "y", false⟩ []), [token 18 22 "tail"]) := by cbv

private def initializer : Expr :=
  .path ⟨6, 7⟩ ⟨⟨6, 7⟩, "y", false⟩ []

private def wildcardStmt : Stmt :=
  .letPattern ⟨0, 8⟩ ⟨0, 3⟩ (.wildcard ⟨4, 5⟩) ⟨5, 6⟩ initializer ⟨7, 8⟩

private theorem wildcardLet (suffix : List TokenTree)
    (init : Parser.localLetInitPrefix 16 8 (token 6 7 "y" :: punctAt 7 ';' :: suffix) =
      .ok (initializer, punctAt 7 ';' :: suffix)) :
    ProductionInitializedLet 16 8
      ([token 0 3 "let", token 4 5 "_", punctAt 5 '=', token 6 7 "y", punctAt 7 ';'] ++ suffix)
      (.wildcard ⟨4, 5⟩) wildcardStmt suffix := by
  refine .statement (semiSpan := ⟨7, 8⟩) (semiSpacing := .alone)
    .wildcard (.omitted ?_) (.equals ?_) init .wildcard
  · rintro ⟨_, _, colon⟩
    cases colon
  · intro fused
    cases fused

example (suffix : List TokenTree)
    (init : Parser.localLetInitPrefix 16 8 (token 6 7 "y" :: punctAt 7 ';' :: suffix) =
      .ok (initializer, punctAt 7 ';' :: suffix)) :
    Parser.initializedLetPrefix 16 8
      ([token 0 3 "let", token 4 5 "_", punctAt 5 '=', token 6 7 "y", punctAt 7 ';'] ++ suffix) =
        .ok (wildcardStmt, suffix) :=
  initializedLetPrefix_complete (wildcardLet suffix init) (by decide)

example : letPrefix "let _=y; tail" = .ok (wildcardStmt, [token 9 13 "tail"]) := by cbv

example : isError (letPrefix "let Some(x) => y; tail") = true := by cbv
example : isError (letPrefix "let _:T=y; tail") = true := by cbv

#print axioms patternPrefixWithFuel_sound
#print axioms patternPrefixWithFuel_complete
#print axioms patternPrefix_sound
#print axioms patternPrefix_complete
#print axioms forPatternHeadPrefix_sound
#print axioms forPatternHeadPrefix_complete
#print axioms initializedLetPrefix_sound
#print axioms initializedLetPrefix_complete

end Silmaril.Languages.Rust.Grammar
