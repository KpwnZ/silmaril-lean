module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Token.CompoundPunctuation.Defs
import Silmaril.Languages.Rust.Token.CompoundPunctuation.Thms
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

namespace Silmaril.Languages.Rust

set_option maxRecDepth 4096

#print axioms parseCompoundPunctuationPrefix_iff
#print axioms parseCompoundPunctuationPrefix_eq_none_iff

private def compoundFromSource (source : String) :
    Except Diagnostic (Option (CompoundPunctuation × List TokenTree)) :=
  ((lex source).bind group).map (parseCompoundPunctuationPrefix ∘ TokenStream.trees)

example : compoundFromSource " =>+ = " =
    .ok (some (⟨.fatArrow, ⟨1, 2⟩, ⟨2, 3⟩, .joint⟩,
      [.leaf ⟨3, 4⟩ (.punct '+' .alone), .leaf ⟨5, 6⟩ (.punct '=' .alone)])) := by cbv

example : compoundFromSource "*= += λ" =
    .ok (some (⟨.starEq, ⟨0, 1⟩, ⟨1, 2⟩, .alone⟩,
      [.leaf ⟨3, 4⟩ (.punct '+' .joint), .leaf ⟨4, 5⟩ (.punct '=' .alone),
       .leaf ⟨6, 8⟩ (.word "λ")])) := by cbv

example : compoundFromSource "+==>" =
    .ok (some (⟨.plusEq, ⟨0, 1⟩, ⟨1, 2⟩, .joint⟩,
      [.leaf ⟨2, 3⟩ (.punct '=' .joint), .leaf ⟨3, 4⟩ (.punct '>' .alone)])) := by cbv

example : [CompoundPunctuationKind.fatArrow, .starEq, .plusEq].map CompoundPunctuationKind.spelling =
    ["=>", "*=", "+="] := rfl

example : ["= >", "=/*gap*/>", "* =", "+ =", "==>", ">>=", "(=>)", "="].all
    (fun source => match compoundFromSource source with | .ok none => true | _ => false) = true := by cbv

example : (match (lex "+==>").bind group with
    | .ok tokens => CompoundPunctuationPrefix tokens.trees ⟨.plusEq, ⟨0, 1⟩, ⟨1, 2⟩, .joint⟩
        [.leaf ⟨2, 3⟩ (.punct '=' .joint), .leaf ⟨3, 4⟩ (.punct '>' .alone)]
    | .error _ => False) := by
  cbv
  exact .plusEq

end Silmaril.Languages.Rust
