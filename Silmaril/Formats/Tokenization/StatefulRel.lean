module

public import Silmaril.Formats.Tokenization.StatefulThms

/-! ## Prop-relational tokenization

`TokenListRel` chains per-token Prop steps via existential intermediate states.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization

universe u

variable {σ Token : Type u}

/-- Per-token Prop relation: `r s input t rest s'` holds when consuming token `t` from
`input` with initial state `s` produces residual `rest` and final state `s'`. -/
def TokenRel (σ Token : Type u) : Type u :=
  σ → List UInt8 → Token → List UInt8 → σ → Prop

/-- List lift via existential intermediate states.
`TokenListRel r s input ts rest s'` holds when tokens `ts` can be consumed from
`input` to `rest` with state threading from `s` to `s'` via `r`. -/
inductive TokenListRel {σ Token : Type u}
    (r : σ → List UInt8 → Token → List UInt8 → σ → Prop) :
    σ → List UInt8 → List Token → List UInt8 → σ → Prop where
  | nil : ∀ (s : σ) (input : List UInt8), TokenListRel r s input [] input s
  | cons : ∀ (s s' s'' : σ) (input mid rest : List UInt8) (t : Token) (ts : List Token),
      r s input t mid s' →
      TokenListRel r s' mid ts rest s'' →
      TokenListRel r s input (t :: ts) rest s''

/-- The per-token relation induced by `tokenOfConsumeUpdate`. -/
def stateConsumeRel (consume : Token → List UInt8 → Option (List UInt8))
    (update : Token → σ → σ) : σ → List UInt8 → Token → List UInt8 → σ → Prop :=
  fun s input t rest s' => consume t input = some rest ∧ s' = update t s

/-- The per-token relation induced by `tokenOfConsume` (state-passthrough). -/
def parserConsumeRel (consume : Token → List UInt8 → Option (List UInt8)) :
    σ → List UInt8 → Token → List UInt8 → σ → Prop :=
  fun s input t rest s' => consume t input = some rest ∧ s' = s

/-- Prop erasure of `Parser.tokenList`: existence of a matching result list. -/
def tokenListMem (consume : Token → List UInt8 → Option (List UInt8))
    (ts : List Token) (input rest : List UInt8) : Prop :=
  ∃ ts' : List Token, (ts', rest) ∈ Parser.tokenList consume ts input

end Silmaril.Formats.Tokenization
