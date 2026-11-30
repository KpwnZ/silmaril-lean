module

meta import Lean.Elab.Tactic.Cbv
import Init.Data.String.Lemmas.TakeDrop
import Silmaril.Languages.Rust.Token.Group.Thms
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
meta import Silmaril.Languages.Rust.Source.Defs
meta import Silmaril.Languages.Rust.Token.Defs
meta import Silmaril.Languages.Rust.Token.Group
meta import Silmaril.Languages.Rust.Token.Group.Defs
meta import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust

private def openSource := "({/** ] */ &'a r#\"}\"#"

private def scanSourceDelimiters (source : String) : Option (Option (List Delimiter)) :=
  (lex source).toOption.map fun raw => scanPhysicalDelimiters (raw.lexemes.map Lexeme.kind) []

private def grouped (source : String) : Except Diagnostic TokenStream :=
  (lex source).bind group

private def issue (source : String) : Option (Phase × ErrorCode × Span × Option Span) :=
  match grouped source with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span, d.relatedSpan)

-- Only the two physical opens and closes participate in this scan.
example : scanSourceDelimiters (openSource ++ "})") = some (some []) := by cbv

-- The grouped stream also contains the synthetic bracket group and split lifetime.
example : (grouped (openSource ++ "})")).toOption.map TokenStream.trees =
    some [.group .paren ⟨0, 1⟩ ⟨22, 23⟩ [.group .brace ⟨1, 2⟩ ⟨21, 22⟩
      [.leaf ⟨2, 10⟩ (.punct '#' .alone),
       .group .bracket ⟨2, 10⟩ ⟨2, 10⟩
         [.leaf ⟨2, 10⟩ (.word "doc"), .leaf ⟨2, 10⟩ (.punct '=' .alone),
          .leaf ⟨2, 10⟩ (.literal .string "\" ] \"")],
       .leaf ⟨11, 12⟩ (.punct '&' .alone), .leaf ⟨12, 13⟩ (.punct '\'' .joint),
       .leaf ⟨13, 14⟩ (.word "a"), .leaf ⟨15, 21⟩ (.literal .rawString "r#\"}\"#")]]] := by
  have name : ("'a".drop 1).toString = "a" := by
    apply String.toList_inj.mp
    rw [String.Slice.toString_eq, String.toList_copy_drop]
    decide
  cbv
  rw [name]

example : (scanSourceDelimiters (openSource ++ "])"), issue (openSource ++ "])")) =
    (some none, some (.group, .mismatchedClose, ⟨21, 22⟩, some ⟨1, 2⟩)) := by cbv

example : (scanSourceDelimiters openSource, issue openSource) =
    (some (some [.brace, .paren]), some (.group, .unclosedGroup, ⟨21, 21⟩, some ⟨1, 2⟩)) := by cbv

section LiteralLeaves

/-- info: 'Silmaril.Languages.Rust.group_literalLeaves_sublist' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms group_literalLeaves_sublist

/-- info: 'Silmaril.Languages.Rust.group_literalLeaves_eq_of_no_doc_comments' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms group_literalLeaves_eq_of_no_doc_comments

example {raw : RawStream} {stream : TokenStream} (h : group raw = .ok stream) :
    (raw.lexemes.filterMap Lexeme.literalLeaf?).Sublist (TokenTree.literalLeavesIn stream.trees) :=
  group_literalLeaves_sublist h

example {raw : RawStream} {stream : TokenStream}
    (h : group raw = .ok stream) (noDocs : .docComment ∉ raw.lexemes.map Lexeme.kind) :
    TokenTree.literalLeavesIn stream.trees = raw.lexemes.filterMap Lexeme.literalLeaf? :=
  group_literalLeaves_eq_of_no_doc_comments h noDocs

private def literalProjections (source : String) : Except Diagnostic
    (List (Span × Leaf) × List (Span × Leaf)) := do
  let raw ← lex source
  let stream ← group raw
  return (raw.lexemes.filterMap Lexeme.literalLeaf?, TokenTree.literalLeavesIn stream.trees)

example :
    let literals : List (Span × Leaf) := [
      (⟨1, 3⟩, .decimal "42"), (⟨11, 15⟩, .literal .hexadecimal "0xff"),
      (⟨20, 23⟩, .literal .string "\"d\""), (⟨25, 32⟩, .literal .rawString "r#\"é\"#")]
    literalProjections "(42 /*x*/ [0xff &'a \"d\"] r#\"é\"#)" = .ok (literals, literals) := by cbv

-- The generated outer string and the physical string share a spelling and kind.
example : literalProjections "(42 /**d*/ [0xff &'a \"d\" /*!e*/] r#\"é\"#)" = .ok ([
      (⟨1, 3⟩, .decimal "42"), (⟨12, 16⟩, .literal .hexadecimal "0xff"),
      (⟨21, 24⟩, .literal .string "\"d\""), (⟨33, 40⟩, .literal .rawString "r#\"é\"#")], [
      (⟨1, 3⟩, .decimal "42"), (⟨4, 10⟩, .literal .string "\"d\""),
      (⟨12, 16⟩, .literal .hexadecimal "0xff"), (⟨21, 24⟩, .literal .string "\"d\""),
      (⟨25, 31⟩, .literal .string "\"e\""), (⟨33, 40⟩, .literal .rawString "r#\"é\"#")]) := by cbv

end LiteralLeaves

end Silmaril.Languages.Rust
