module

public import Silmaril.Formats.Tokenization.Stateful
import Silmaril.Proofs.Formats.Tokenization.Stateful

/-!
## Theorems for stateful nondeterministic prefix parsers

Stated theorems for `Silmaril.Formats.Tokenization.StateParser`.
Proof bodies live in `Silmaril.Proofs.Formats.Tokenization.Stateful`.
-/

public section

namespace Silmaril.Formats.Tokenization

universe u

-- ─── LawfulMonad isolation ────────────────────────────────────────────────────

/-- `StateParser σ` satisfies all monad laws for any state type `σ`.
No additional hypotheses are required. -/
instance {σ : Type u} : LawfulMonad (StateParser σ) :=
  LawfulMonad.mk' _
    Proofs.Formats.Tokenization.StateParser.id_map
    Proofs.Formats.Tokenization.StateParser.pure_bind
    Proofs.Formats.Tokenization.StateParser.bind_assoc

-- ─── `ofParser` state threading ───────────────────────────────────────────────

/-- Embedding a pure `Parser` passes the incoming state through to every result.
This is the **state-relational lift**: a pure parser's membership corresponds exactly
to stateful membership with `s' = s`. -/
theorem StateParser.stateRel_ofParser {σ : Type u} {Token : Type u}
    (p : Parser Token) (s s' : σ) (input : List UInt8) (t : Token) (rest : List UInt8) :
    StateParser.StateRel (StateParser.ofParser p) s input t rest s' ↔
      (t, rest) ∈ p input ∧ s' = s :=
  Proofs.Formats.Tokenization.StateParser.stateRel_ofParser p s s' input t rest

-- ─── Token consumer membership ────────────────────────────────────────────────

variable {σ : Type u} {Token : Type u}
  {consume : Token → List UInt8 → Option (List UInt8)}

/-- Membership in `tokenOfConsume` matches the executable consumer and passes
state unchanged. -/
theorem StateParser.mem_tokenOfConsume
    {t t' : Token} {s s' : σ} {input rest : List UInt8} :
    StateParser.StateRel (StateParser.tokenOfConsume consume t) s input t' rest s' ↔
      t' = t ∧ consume t input = some rest ∧ s' = s :=
  Proofs.Formats.Tokenization.StateParser.mem_tokenOfConsume consume

/-- Membership in `tokenOfConsumeUpdate` matches the executable consumer and
applies `update` to the state. -/
theorem StateParser.mem_tokenOfConsumeUpdate (update : Token → σ → σ)
    {t t' : Token} {s s' : σ} {input rest : List UInt8} :
    StateParser.StateRel
      (StateParser.tokenOfConsumeUpdate consume update t) s input t' rest s' ↔
      t' = t ∧ consume t input = some rest ∧ s' = update t s :=
  Proofs.Formats.Tokenization.StateParser.mem_tokenOfConsumeUpdate consume update

-- ─── Sequential composition via `tokenList` ───────────────────────────────────

@[simp] theorem StateParser.tokenList_nil
    {consume : Token → List UInt8 → Option (List UInt8)} {s : σ} {input : List UInt8} :
    StateParser.tokenList consume ([] : List Token) s input = [([], input, s)] := rfl

/-- `tokenList` on `t :: ts` unfolds: try `t`, then try `ts` on the residual,
threading state through each step. -/
theorem StateParser.tokenList_cons (t : Token) (ts : List Token)
    {consume : Token → List UInt8 → Option (List UInt8)} (s : σ) (input : List UInt8) :
    StateParser.tokenList consume (t :: ts) s input =
      (StateParser.tokenOfConsume consume t s input).flatMap fun (matched, rest, s') =>
        (StateParser.tokenList consume ts s' rest).map fun (tail, rest', s'') =>
          (matched :: tail, rest', s'') :=
  Proofs.Formats.Tokenization.StateParser.tokenList_cons t ts consume s input

/-- **Append / composition law for stateful `tokenList`.**
Running two token lists in sequence equals running their concatenation,
with state threading from the first run into the second. -/
theorem StateParser.tokenList_append
    {consume : Token → List UInt8 → Option (List UInt8)} (ts₁ ts₂ : List Token)
    (s : σ) (input : List UInt8) :
    StateParser.tokenList consume (ts₁ ++ ts₂) s input =
      (StateParser.tokenList consume ts₁ s input).flatMap fun (r₁, mid, s') =>
        (StateParser.tokenList consume ts₂ s' mid).map fun (r₂, rest, s'') =>
          (r₁ ++ r₂, rest, s'') :=
  Proofs.Formats.Tokenization.StateParser.tokenList_append consume ts₁ ts₂ s input

/-- Every result of `tokenList` has its first component equal to `ts`. -/
theorem StateParser.tokenList_fst
    {consume : Token → List UInt8 → Option (List UInt8)} {ts : List Token}
    {s : σ} {input : List UInt8} {ts' : List Token} {rest : List UInt8} {s' : σ} :
    (ts', rest, s') ∈ StateParser.tokenList consume ts s input → ts' = ts :=
  Proofs.Formats.Tokenization.StateParser.tokenList_fst

/-- **State threading law**: `tokenList` with pure consumers preserves the
initial state unchanged through all steps. -/
theorem StateParser.tokenList_state_passthrough
    {consume : Token → List UInt8 → Option (List UInt8)} {ts : List Token}
    {s : σ} {input : List UInt8} {ts' : List Token} {rest : List UInt8} {s' : σ} :
    (ts', rest, s') ∈ StateParser.tokenList consume ts s input → s' = s :=
  Proofs.Formats.Tokenization.StateParser.tokenList_state_passthrough consume

-- ─── Relational correctness ────────────────────────────────────────────────────

variable {R : Family Token}

/-- Sound consumer: `tokenList` results witness an admissible postfix. -/
theorem StateParser.tokenList_sound (hs : Sound R consume) {ts : List Token}
    {s : σ} {input : List UInt8} {ts' : List Token} {rest : List UInt8} {s' : σ} :
    (ts', rest, s') ∈ StateParser.tokenList consume ts s input →
      Postfix (lift R ts) input rest :=
  Proofs.Formats.Tokenization.StateParser.tokenList_sound hs

/-- Complete consumer: every admissible postfix is witnessed by a `tokenList` result
(with the initial state preserved). -/
theorem StateParser.tokenList_complete (hc : Complete R consume) {ts : List Token}
    {s : σ} {input rest : List UInt8} :
    Postfix (lift R ts) input rest →
      ∃ ts' : List Token, (ts', rest, s) ∈ StateParser.tokenList consume ts s input :=
  Proofs.Formats.Tokenization.StateParser.tokenList_complete hc

-- ─── `tokenListUpdate` composition ────────────────────────────────────────────

/-- **Append / composition law for `tokenListUpdate`.**
State accumulates through the first list and continues into the second. -/
theorem StateParser.tokenListUpdate_append (update : Token → σ → σ)
    {consume : Token → List UInt8 → Option (List UInt8)} (ts₁ ts₂ : List Token)
    (s : σ) (input : List UInt8) :
    StateParser.tokenListUpdate consume update (ts₁ ++ ts₂) s input =
      (StateParser.tokenListUpdate consume update ts₁ s input).flatMap
        fun (r₁, mid, s') =>
          (StateParser.tokenListUpdate consume update ts₂ s' mid).map
            fun (r₂, rest, s'') => (r₁ ++ r₂, rest, s'') :=
  Proofs.Formats.Tokenization.StateParser.tokenListUpdate_append consume update ts₁ ts₂ s input

end Silmaril.Formats.Tokenization
