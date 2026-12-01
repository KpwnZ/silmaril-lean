module

public import Silmaril.Formats.Tokenization.Monadic
import Silmaril.Proofs.Formats.Tokenization.Monadic

/-!
## Theorems for nondeterministic prefix parsers

Stated theorems for `Silmaril.Formats.Tokenization.Parser`.
Proof bodies live in `Silmaril.Proofs.Formats.Tokenization.Monadic`.
-/

public section

namespace Silmaril.Formats.Tokenization

universe u v

-- ─── LawfulMonad isolation ────────────────────────────────────────────────────

/-- `Parser` satisfies all monad laws.  No additional hypotheses are required:
the laws hold for any input list by definition of `List.flatMap`. -/
instance : LawfulMonad Parser :=
  LawfulMonad.mk' _
    Proofs.Formats.Tokenization.Parser.id_map
    Proofs.Formats.Tokenization.Parser.pure_bind
    Proofs.Formats.Tokenization.Parser.bind_assoc

-- ─── Structural laws ──────────────────────────────────────────────────────────

/-- `orElse` exactly appends the two result lists in order. -/
theorem Parser.orElse_eq {α : Type u} (p : Parser α) (q : Unit → Parser α)
    (input : List UInt8) :
    Parser.orElse p q input = p input ++ q () input := rfl

/-- `literal spelling` succeeds exactly when the input begins with `spelling`. -/
theorem Parser.literal_mem_iff {spelling input rest : List UInt8} :
    (spelling, rest) ∈ Parser.literal spelling input ↔ input = spelling ++ rest :=
  Proofs.Formats.Tokenization.Parser.literal_mem_iff

-- ─── Relational erasure: correspondence with `Family` / `Postfix` ─────────────

variable {Token : Type v} {R : Family Token}
  {consume : Token → List UInt8 → Option (List UInt8)}

/-- **Pointwise-to-list correspondence.**
Membership in `tokenOfConsume consume t input` is equivalent to
`consume t input = some rest`.  This bridges the relational `Postfix (R t) input rest`
world (using `Sound` / `Complete`) to the list-monadic `Parser` world. -/
theorem Parser.mem_tokenOfConsume_iff {t t' : Token} {input rest : List UInt8} :
    (t', rest) ∈ Parser.tokenOfConsume consume t input ↔
      t' = t ∧ consume t input = some rest :=
  Proofs.Formats.Tokenization.Parser.mem_tokenOfConsume_iff consume

/-- A result of `tokenOfConsume consume t` is an admissible postfix when `consume`
is sound for `R`. -/
theorem Parser.tokenOfConsume_sound (hs : Sound R consume) {t : Token}
    {input rest : List UInt8} :
    (t, rest) ∈ Parser.tokenOfConsume consume t input → Postfix (R t) input rest :=
  Proofs.Formats.Tokenization.Parser.tokenOfConsume_sound hs

/-- When `consume` is complete for `R`, every admissible postfix appears as a
result of `tokenOfConsume consume t`. -/
theorem Parser.tokenOfConsume_complete (hc : Complete R consume) {t : Token}
    {input rest : List UInt8} :
    Postfix (R t) input rest → (t, rest) ∈ Parser.tokenOfConsume consume t input :=
  Proofs.Formats.Tokenization.Parser.tokenOfConsume_complete hc

-- ─── Sequential composition via `tokenList` ───────────────────────────────────

@[simp] theorem Parser.tokenList_nil {Token : Type v}
    {consume : Token → List UInt8 → Option (List UInt8)} {input : List UInt8} :
    Parser.tokenList consume ([] : List Token) input = [([], input)] := rfl

/-- `tokenList` on `t :: ts` unfolds: try `t`, then try `ts` on the residual. -/
theorem Parser.tokenList_cons {Token : Type v} (t : Token) (ts : List Token)
    {consume : Token → List UInt8 → Option (List UInt8)} (input : List UInt8) :
    Parser.tokenList consume (t :: ts) input =
      (Parser.tokenOfConsume consume t input).flatMap fun (matched, rest) =>
        (Parser.tokenList consume ts rest).map fun (tail, rest') =>
          (matched :: tail, rest') :=
  Proofs.Formats.Tokenization.Parser.tokenList_cons t ts consume input

/-- Running two token lists in sequence equals running their concatenation.
This is the **append / composition** law for `tokenList`. -/
theorem Parser.tokenList_append {Token : Type v}
    {consume : Token → List UInt8 → Option (List UInt8)} (ts₁ ts₂ : List Token)
    (input : List UInt8) :
    Parser.tokenList consume (ts₁ ++ ts₂) input =
      (Parser.tokenList consume ts₁ input).flatMap fun (r₁, mid) =>
        (Parser.tokenList consume ts₂ mid).map fun (r₂, rest) => (r₁ ++ r₂, rest) :=
  Proofs.Formats.Tokenization.Parser.tokenList_append consume ts₁ ts₂ input

/-- Every result of `tokenList` has its first component equal to `ts`. -/
theorem Parser.tokenList_fst {Token : Type v}
    {consume : Token → List UInt8 → Option (List UInt8)} {ts : List Token}
    {input : List UInt8} {ts' : List Token} {rest : List UInt8} :
    (ts', rest) ∈ Parser.tokenList consume ts input → ts' = ts :=
  Proofs.Formats.Tokenization.Parser.tokenList_fst

/-- Sound consumer: every `tokenList` result witnesses an admissible postfix. -/
theorem Parser.tokenList_sound (hs : Sound R consume) {ts : List Token}
    {input : List UInt8} {ts' : List Token} {rest : List UInt8} :
    (ts', rest) ∈ Parser.tokenList consume ts input → Postfix (lift R ts) input rest :=
  Proofs.Formats.Tokenization.Parser.tokenList_sound hs

/-- Complete consumer: every admissible postfix is witnessed by a `tokenList` result. -/
theorem Parser.tokenList_complete (hc : Complete R consume) {ts : List Token}
    {input rest : List UInt8} :
    Postfix (lift R ts) input rest →
      ∃ ts' : List Token, (ts', rest) ∈ Parser.tokenList consume ts input :=
  Proofs.Formats.Tokenization.Parser.tokenList_complete hc

end Silmaril.Formats.Tokenization
