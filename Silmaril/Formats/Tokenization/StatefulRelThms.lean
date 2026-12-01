module

public import Silmaril.Formats.Tokenization.StatefulRel
import Silmaril.Proofs.Formats.Tokenization.StatefulRel

/-!
## Theorems for Prop-relational tokenization

Stated theorems for `TokenListRel` and `tokenListMem`.
Proof bodies live in `Silmaril.Proofs.Formats.Tokenization.StatefulRel`.
-/

public section

namespace Silmaril.Formats.Tokenization

universe u

-- ─── TokenListRel ↔ tokenListUpdate membership ───────────────────────────────

/-- **State-updating case**: `TokenListRel` with `stateConsumeRel` is equivalent to
membership in `StateParser.tokenListUpdate`. -/
theorem tokenListRel_iff_mem_tokenListUpdate {σ Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8))
    (update : Token → σ → σ)
    {s : σ} {input : List UInt8} {ts : List Token} {rest : List UInt8} {s' : σ} :
    TokenListRel (stateConsumeRel consume update) s input ts rest s' ↔
      (ts, rest, s') ∈ StateParser.tokenListUpdate consume update ts s input :=
  Proofs.Formats.Tokenization.tokenListRel_iff_mem_tokenListUpdate consume update

/-- **State-passthrough case**: `TokenListRel` with `parserConsumeRel` is equivalent to
membership in `StateParser.tokenList`. -/
theorem tokenListRel_iff_mem_tokenList {σ Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8))
    {s : σ} {input : List UInt8} {ts : List Token} {rest : List UInt8} {s' : σ} :
    TokenListRel (parserConsumeRel consume) s input ts rest s' ↔
      (ts, rest, s') ∈ StateParser.tokenList consume ts s input :=
  Proofs.Formats.Tokenization.tokenListRel_iff_mem_tokenList consume

-- ─── Prop erasure for Parser.tokenList ───────────────────────────────────────

theorem tokenListMem_iff {Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8))
    {ts : List Token} {input rest : List UInt8} :
    tokenListMem consume ts input rest ↔
      ∃ ts' : List Token, (ts', rest) ∈ Parser.tokenList consume ts input :=
  Proofs.Formats.Tokenization.tokenListMem_iff consume

/-- Complete consumer: every admissible postfix is witnessed by `tokenListMem`. -/
theorem tokenListMem_complete {Token : Type u}
    {R : Family Token} {consume : Token → List UInt8 → Option (List UInt8)}
    (hc : Complete R consume) {ts : List Token} {input rest : List UInt8} :
    Postfix (lift R ts) input rest → tokenListMem consume ts input rest :=
  Proofs.Formats.Tokenization.tokenListMem_complete hc

/-- Sound consumer: `tokenListMem` witnesses an admissible postfix. -/
theorem tokenListMem_sound {Token : Type u}
    {R : Family Token} {consume : Token → List UInt8 → Option (List UInt8)}
    (hs : Sound R consume) {ts : List Token} {input rest : List UInt8} :
    tokenListMem consume ts input rest → Postfix (lift R ts) input rest :=
  Proofs.Formats.Tokenization.tokenListMem_sound hs

end Silmaril.Formats.Tokenization
