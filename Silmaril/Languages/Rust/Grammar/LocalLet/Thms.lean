module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.LocalLet

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Production success derives the exact initialized statement and remaining
siblings. The type and initializer use the existing delegates at this fuel. -/
theorem initializedLetPrefix_sound {fuel eofByte : Nat} {trees rest : List TokenTree}
    {stmt : Stmt} (h : Parser.initializedLetPrefix fuel eofByte trees = .ok (stmt, rest)) :
    ∃ pat, ProductionInitializedLet fuel eofByte trees pat stmt rest :=
  Proofs.Languages.Rust.Grammar.initializedLetPrefix_sound h

/-- The pattern bound suffices for the wrapper given the specified type and
initializer delegate successes. The theorem stops at the written semicolon. -/
theorem initializedLetPrefix_complete {fuel eofByte : Nat} {trees rest : List TokenTree}
    {pat : Pattern} {stmt : Stmt} (h : ProductionInitializedLet fuel eofByte trees pat stmt rest)
    (enough : patternWeight pat ≤ fuel) :
    Parser.initializedLetPrefix fuel eofByte trees = .ok (stmt, rest) :=
  Proofs.Languages.Rust.Grammar.initializedLetPrefix_complete h enough

end Silmaril.Languages.Rust.Grammar
