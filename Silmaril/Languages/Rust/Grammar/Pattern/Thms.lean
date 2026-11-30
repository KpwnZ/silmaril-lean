module

public import Silmaril.Languages.Rust.Grammar.Pattern.Defs
public import Silmaril.Languages.Rust.Grammar.Parser
import Silmaril.Proofs.Languages.Rust.Grammar.Pattern

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Successful recognition at any fuel derives the exact pattern and suffix. -/
theorem patternPrefixWithFuel_sound {fuel eofByte : Nat} {trees rest : List TokenTree}
    {pat : Pattern} (h : Parser.patternPrefixWithFuel fuel eofByte trees = .ok (pat, rest)) :
    PatternPrefix trees pat rest :=
  Proofs.Languages.Rust.Grammar.patternPrefixWithFuel_sound h

/-- A pattern's weight suffices for any derivation regardless of the length of
its unconsumed sibling suffix. -/
theorem patternPrefixWithFuel_complete {fuel eofByte : Nat} {trees rest : List TokenTree}
    {pat : Pattern} (h : PatternPrefix trees pat rest) (enough : patternWeight pat ≤ fuel) :
    Parser.patternPrefixWithFuel fuel eofByte trees = .ok (pat, rest) :=
  Proofs.Languages.Rust.Grammar.patternPrefixWithFuel_complete h enough

/-- Soundness of the source-sized pattern entry point. -/
theorem patternPrefix_sound {eofByte : Nat} {trees rest : List TokenTree} {pat : Pattern}
    (h : Parser.patternPrefix eofByte trees = .ok (pat, rest)) : PatternPrefix trees pat rest :=
  Proofs.Languages.Rust.Grammar.patternPrefix_sound h

/-- Completeness when the source-sized budget covers the pattern's weight. -/
theorem patternPrefix_complete {eofByte : Nat} {trees rest : List TokenTree} {pat : Pattern}
    (h : PatternPrefix trees pat rest) (enough : patternWeight pat ≤ 8 * eofByte + 16) :
    Parser.patternPrefix eofByte trees = .ok (pat, rest) :=
  Proofs.Languages.Rust.Grammar.patternPrefix_complete h enough

/-- Soundness for the production pattern and `in` portion of a `for` header. -/
theorem forPatternHeadPrefix_sound {fuel eofByte : Nat} {trees rest : List TokenTree}
    {pat : Pattern} {inSpan : Span}
    (h : Parser.forPatternHeadPrefix fuel eofByte trees = .ok ((pat, inSpan), rest)) :
    ForPatternHead trees pat inSpan rest :=
  Proofs.Languages.Rust.Grammar.forPatternHeadPrefix_sound h

/-- Every derived pattern and `in` is consumed with enough pattern fuel. -/
theorem forPatternHeadPrefix_complete {fuel eofByte : Nat} {trees rest : List TokenTree}
    {pat : Pattern} {inSpan : Span} (h : ForPatternHead trees pat inSpan rest)
    (enough : patternWeight pat ≤ fuel) :
    Parser.forPatternHeadPrefix fuel eofByte trees = .ok ((pat, inSpan), rest) :=
  Proofs.Languages.Rust.Grammar.forPatternHeadPrefix_complete h enough

end Silmaril.Languages.Rust.Grammar
