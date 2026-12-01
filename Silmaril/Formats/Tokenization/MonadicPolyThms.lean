module

public import Silmaril.Formats.Tokenization.MonadicPoly
import Silmaril.Proofs.Formats.Tokenization.MonadicPoly

/-!
## Theorems for effect-polymorphic prefix parsers

Stated theorems for `Silmaril.Formats.Tokenization.PrefixParser`.
Proof bodies live in `Silmaril.Proofs.Formats.Tokenization.MonadicPoly`.
-/

public section

namespace Silmaril.Formats.Tokenization

universe u

@[simp] theorem PrefixParser.tokenList_nil {m : Type u → Type u} [Monad m]
    {Token : Type u} (step : Token → PrefixParser m Token)
    (input : List UInt8) :
    PrefixParser.tokenList step ([] : List Token) input = pure ([], input) :=
  Proofs.Formats.Tokenization.PrefixParser.tokenList_nil step input

theorem PrefixParser.tokenList_cons {m : Type u → Type u} [Monad m]
    {Token : Type u} (step : Token → PrefixParser m Token)
    (t : Token) (ts : List Token) (input : List UInt8) :
    PrefixParser.tokenList step (t :: ts) input =
      (step t input >>= fun (matched, rest) =>
        PrefixParser.tokenList step ts rest >>= fun (tail, rest') =>
          pure (matched :: tail, rest')) :=
  Proofs.Formats.Tokenization.PrefixParser.tokenList_cons step t ts input

/-- Running two token lists in sequence equals running their concatenation.
This is the **append / composition** law for `PrefixParser.tokenList`. -/
theorem PrefixParser.tokenList_append {m : Type u → Type u} [Monad m] [LawfulMonad m]
    {Token : Type u} (step : Token → PrefixParser m Token)
    (ts₁ ts₂ : List Token) (input : List UInt8) :
    PrefixParser.tokenList step (ts₁ ++ ts₂) input =
      (PrefixParser.tokenList step ts₁ input >>= fun (r₁, mid) =>
        PrefixParser.tokenList step ts₂ mid >>= fun (r₂, rest) =>
          pure (r₁ ++ r₂, rest)) :=
  Proofs.Formats.Tokenization.PrefixParser.tokenList_append step ts₁ ts₂ input

end Silmaril.Formats.Tokenization
