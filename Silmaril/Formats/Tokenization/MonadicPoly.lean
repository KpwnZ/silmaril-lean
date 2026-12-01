module

public import Silmaril.Formats.Tokenization.Monadic

/-! ## Effect-polymorphic prefix parsers

`PrefixParser m α` generalises `Parser α` by replacing `List` with any monad `m`.
`Parser α = PrefixParser List α`.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization

universe u

/-- A prefix parser over monad `m`. Generalises `Parser` by replacing `List` with
any monad. `Parser α = PrefixParser List α`. -/
def PrefixParser (m : Type u → Type u) (α : Type u) : Type u :=
  List UInt8 → m (α × List UInt8)

namespace PrefixParser

variable {m : Type u → Type u} [Monad m] {α : Type u}

/-- Parse all tokens in `ts` from left to right using step, threading residual input. -/
def tokenList {Token : Type u}
    (step : Token → PrefixParser m Token) :
    List Token → PrefixParser m (List Token)
  | [] => fun input => pure ([], input)
  | t :: ts => fun input => do
      let (matched, rest) ← step t input
      let (tail, rest') ← tokenList step ts rest
      pure (matched :: tail, rest')

end PrefixParser

end Silmaril.Formats.Tokenization
