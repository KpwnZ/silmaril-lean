module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Languages.Rust.Grammar.LocalLet.Type.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

/-! # Scoped annotation correspondence and production boundary fixtures -/

namespace Silmaril.Languages.Rust.Grammar

set_option maxRecDepth 4096

private def identAt (start stop : Nat) (text : String) (raw := false) : Ident :=
  ⟨⟨start, stop⟩, text, raw⟩

private def wordAt (start stop : Nat) (spelling : String) : TokenTree :=
  .leaf ⟨start, stop⟩ (.word spelling)

private def punctAt (start : Nat) (ch : Char) (spacing := Spacing.alone) : TokenTree :=
  .leaf ⟨start, start + 1⟩ (.punct ch spacing)

private def pointee : Ty :=
  .path ⟨20, 26⟩ (identAt 20 26 "type" true) []

private def annotation : Ty :=
  .ref ⟨14, 26⟩ none .immutable (.ref ⟨15, 26⟩ none .mutable pointee)

private def typeTokens : List TokenTree :=
  [punctAt 14 '&' .joint, punctAt 15 '&', wordAt 16 19 "mut", wordAt 20 26 "r#type"]

private theorem annotationDerives (suffix : List TokenTree) :
    LetTypePrefix (typeTokens ++ punctAt 27 '=' :: suffix) annotation
      (punctAt 27 '=' :: suffix) 3 := by
  exact .sharedRef (.mutableRef (.named
    (.raw (by decide) (by decide) (by decide) (by decide)) (.equals (by intro h; cases h))))

-- Three units of type fuel suffice independently of the suffix or EOF.
example (eof : Nat) (suffix : List TokenTree) :
    Parser.localLetTypePrefix 3 eof (typeTokens ++ punctAt 27 '=' :: suffix) =
      .ok (annotation, punctAt 27 '=' :: suffix, eof) :=
  (localLetTypePrefix_iff (annotationDerives suffix)).mpr ⟨by decide, rfl, rfl, rfl⟩

example (eof : Nat) (suffix : List TokenTree) (result : Ty) (rest : List TokenTree) (endByte : Nat) :
    Parser.localLetTypePrefix 2 eof (typeTokens ++ punctAt 27 '=' :: suffix) ≠
      .ok (result, rest, endByte) := by
  intro success
  have h := (localLetTypePrefix_iff (annotationDerives suffix)).mp success
  omega

private def letTokens : List TokenTree :=
  [wordAt 0 3 "let", wordAt 4 7 "mut", wordAt 8 12 "r#λ", punctAt 12 ':'] ++
    typeTokens ++ [punctAt 27 '=', wordAt 29 30 "y", punctAt 30 ';']

private def initializer : Expr :=
  .path ⟨29, 30⟩ (identAt 29 30 "y") []

private def letStmt : Stmt :=
  .letBind ⟨0, 31⟩ ⟨⟨4, 12⟩, identAt 8 12 "λ" true, .mutable⟩ (some annotation) initializer

private theorem letDerives (suffix : List TokenTree)
    (init : Parser.localLetInitPrefix 16 36 (wordAt 29 30 "y" :: punctAt 30 ';' :: suffix) = .ok
      (initializer, punctAt 30 ';' :: suffix)) :
    ScopedInitializedLet 16 36 (letTokens ++ suffix)
      (.mutIdent ⟨4, 7⟩ (identAt 8 12 "λ" true)) letStmt suffix := by
  refine .statement
    (.mutIdent (.raw (by decide) (by decide) (by decide) (by decide)) ?_)
    (.written (.colon ?_) ⟨rfl, 3, annotationDerives _, by decide⟩)
    (.equals ?_) init (.named (.mutIdent _ _))
  · intro bad
    cases bad with
    | separator sep => cases sep
  · rintro ⟨_, _, sep⟩
    cases sep
  · intro fused
    cases fused

example (suffix : List TokenTree)
    (init : Parser.localLetInitPrefix 16 36 (wordAt 29 30 "y" :: punctAt 30 ';' :: suffix) = .ok
      (initializer, punctAt 30 ';' :: suffix)) :
    Parser.initializedLetPrefix 16 36 (letTokens ++ suffix) = .ok (letStmt, suffix) :=
  scopedInitializedLetPrefix_complete (letDerives suffix init) (by decide)

private def letPrefix (source : String) : Except Diagnostic (Stmt × List TokenTree) := do
  let stream ← (lex source).bind group
  Parser.initializedLetPrefix 16 stream.eofByte stream.trees

example : letPrefix "let mut r#λ: &&mut r#type = y; next" =
    .ok (letStmt, [wordAt 32 36 "next"]) := by cbv

example : Frontend.parseExpr "{let x:&()=y; x}" =
    .ok (.block (.mk ⟨0, 16⟩ [
      .letBind ⟨1, 13⟩ ⟨⟨5, 6⟩, identAt 5 6 "x", .immutable⟩
        (some (.ref ⟨7, 10⟩ none .immutable (.unit ⟨8, 10⟩)))
        (.path ⟨11, 12⟩ (identAt 11 12 "y") [])]
      (some (.path ⟨14, 15⟩ (identAt 14 15 "x") [])))) := by cbv

-- The production path carrier does not distinguish T<> from T except by
-- its span. The independent relation distinguishes the written angle tokens.
example : ¬ ∃ ty rest depth, LetTypePrefix
    [wordAt 0 1 "T", punctAt 1 '<' .joint, punctAt 2 '>', punctAt 4 '='] ty rest depth := by
  rintro ⟨_, _, _, derives⟩
  cases derives with
  | named _ stop => cases stop

example : letPrefix "let x: T<> = y;" =
    .ok (.letBind ⟨0, 15⟩ ⟨⟨4, 5⟩, identAt 4 5 "x", .immutable⟩
      (some (.path ⟨7, 10⟩ (identAt 7 8 "T") []))
      (.path ⟨13, 14⟩ (identAt 13 14 "y") []), []) := by cbv

private def issue (source : String) : Option (Phase × ErrorCode × Span) :=
  match letPrefix source with
  | .error d => some (d.phase, d.code, d.span)
  | .ok _ => none

example : issue "let x: &&mut = y;" = some (.parse, .expected, ⟨13, 14⟩) := by cbv
example : issue "let x: T == y;" = some (.parse, .expected, ⟨9, 10⟩) := by cbv
example : issue "let x: &() = y next" = some (.parse, .expected, ⟨15, 19⟩) := by cbv

#print axioms localLetTypePrefix_iff
#print axioms scopedInitializedLetPrefix_sound
#print axioms scopedInitializedLetPrefix_complete

end Silmaril.Languages.Rust.Grammar
