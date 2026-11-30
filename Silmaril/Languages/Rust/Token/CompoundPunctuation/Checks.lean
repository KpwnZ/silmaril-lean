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
#print axioms compoundPunctuationPrefix_width

private def compoundFromSource (source : String) :
    Except Diagnostic (Option (CompoundPunctuation × List TokenTree)) :=
  ((lex source).bind group).map (parseCompoundPunctuationPrefix ∘ TokenStream.trees)

example : compoundFromSource " =>+ = " =
    .ok (some (⟨.fatArrow, ⟨1, 2⟩, ⟨2, 3⟩, .joint, none⟩,
      [.leaf ⟨3, 4⟩ (.punct '+' .alone), .leaf ⟨5, 6⟩ (.punct '=' .alone)])) := by cbv

example : compoundFromSource "*= += λ" =
    .ok (some (⟨.starEq, ⟨0, 1⟩, ⟨1, 2⟩, .alone, none⟩,
      [.leaf ⟨3, 4⟩ (.punct '+' .joint), .leaf ⟨4, 5⟩ (.punct '=' .alone),
       .leaf ⟨6, 8⟩ (.word "λ")])) := by cbv

example : compoundFromSource "+==>" =
    .ok (some (⟨.plusEq, ⟨0, 1⟩, ⟨1, 2⟩, .joint, none⟩,
      [.leaf ⟨2, 3⟩ (.punct '=' .joint), .leaf ⟨3, 4⟩ (.punct '>' .alone)])) := by cbv

example : compoundFromSource "...+" =
    .ok (some (⟨.dotDotDot, ⟨0, 1⟩, ⟨2, 3⟩, .joint, some ⟨1, 2⟩⟩,
      [.leaf ⟨3, 4⟩ (.punct '+' .alone)])) := by cbv

example : compoundFromSource "..=+=λ" =
    .ok (some (⟨.dotDotEq, ⟨0, 1⟩, ⟨2, 3⟩, .joint, some ⟨1, 2⟩⟩,
      [.leaf ⟨3, 4⟩ (.punct '+' .joint), .leaf ⟨4, 5⟩ (.punct '=' .alone),
       .leaf ⟨5, 7⟩ (.word "λ")])) := by cbv

example : (compoundFromSource "..=+=λ").map
    (fun result => result.bind (fun (_, rest) => parseCompoundPunctuationPrefix rest)) =
    .ok (some (⟨.plusEq, ⟨3, 4⟩, ⟨4, 5⟩, .alone, none⟩, [.leaf ⟨5, 7⟩ (.word "λ")])) := by cbv

example : compoundFromSource "....+" =
    .ok (some (⟨.dotDotDot, ⟨0, 1⟩, ⟨2, 3⟩, .joint, some ⟨1, 2⟩⟩,
      [.leaf ⟨3, 4⟩ (.punct '.' .joint), .leaf ⟨4, 5⟩ (.punct '+' .alone)])) := by cbv

example : compoundFromSource ".. .+" =
    .ok (some (⟨.dotDot, ⟨0, 1⟩, ⟨1, 2⟩, .alone, none⟩,
      [.leaf ⟨3, 4⟩ (.punct '.' .joint), .leaf ⟨4, 5⟩ (.punct '+' .alone)])) := by cbv

example : compoundFromSource "..+" =
    .ok (some (⟨.dotDot, ⟨0, 1⟩, ⟨1, 2⟩, .joint, none⟩, [.leaf ⟨2, 3⟩ (.punct '+' .alone)])) := by cbv

example : [CompoundPunctuationKind.fatArrow, .starEq, .plusEq, .dotDot, .dotDotDot, .dotDotEq].map
    (fun kind => (kind.spelling, kind.width)) =
    [("=>", 2), ("*=", 2), ("+=", 2), ("..", 2), ("...", 3), ("..=", 3)] := rfl

example : ["= >", "=/*gap*/>", "* =", "+ =", "==>", ">>=", "(=>)", "=", ". ..", "./*x*/.."].all
    (fun source => match compoundFromSource source with | .ok none => true | _ => false) = true := by cbv

example : (match (lex "+==>").bind group with
    | .ok tokens => CompoundPunctuationPrefix tokens.trees ⟨.plusEq, ⟨0, 1⟩, ⟨1, 2⟩, .joint, none⟩
        [.leaf ⟨2, 3⟩ (.punct '=' .joint), .leaf ⟨3, 4⟩ (.punct '>' .alone)]
    | .error _ => False) := by
  cbv
  exact .plusEq

example : (match (lex "...+").bind group with
    | .ok tokens => ¬ CompoundPunctuationPrefix tokens.trees ⟨.dotDot, ⟨0, 1⟩, ⟨1, 2⟩, .joint, none⟩
        [.leaf ⟨2, 3⟩ (.punct '.' .joint), .leaf ⟨3, 4⟩ (.punct '+' .alone)]
    | .error _ => False) := by
  cbv
  intro written
  cases written with
  | dotDot boundary => exact boundary .dot

end Silmaril.Languages.Rust
