module

public import Silmaril.Formats.Tokenization.Monadic

/-!
## Stateful nondeterministic prefix parsers

A `StateParser σ α` threads an explicit state `σ` through the parse,
returning all admissible `(result, remaining-input, final-state)` triples in order.

The monad sequences parsers left-to-right, threading both the residual input
**and** the state from one step to the next.  All monad laws hold unconditionally
(`LawfulMonad (StateParser σ)`, proved in `Silmaril.Proofs.Formats.Tokenization.Stateful`).

`StateParser.ofParser` embeds a pure `Parser` (state passes through unchanged).
`StateParser.tokenOfConsumeUpdate` runs a consumer and updates state on each matched token.
See `Silmaril.Formats.Tokenization.StatefulThms` for the stated theorems.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization

universe u

/-- Nondeterministic stateful prefix parser over `List UInt8`.
Maps `(initial-state, input)` to all admissible `(result, remaining-input, final-state)`
triples in order. -/
def StateParser (σ : Type u) (α : Type u) : Type u :=
  σ → List UInt8 → List (α × List UInt8 × σ)

namespace StateParser

variable {σ α β : Type u}

protected def pure (a : α) : StateParser σ α :=
  fun s input => [(a, input, s)]

/-- Monadic bind: for every `(a, rest, s')` from `p s input`,
collect all results of `f a s' rest`.  State threads from `p` into `f`. -/
protected def bind (p : StateParser σ α) (f : α → StateParser σ β) :
    StateParser σ β :=
  fun s input => (p s input).flatMap fun (a, rest, s') => f a s' rest

instance : Monad (StateParser σ) where
  pure := StateParser.pure
  bind := StateParser.bind

/-- Failure: no admissible parses. -/
def failure : StateParser σ α := fun _ _ => []

/-- Ordered nondeterministic choice. All results of `p` precede all results of `q`.
Duplicates from either branch are preserved. -/
def orElse (p : StateParser σ α) (q : Unit → StateParser σ α) : StateParser σ α :=
  fun s input => p s input ++ q () s input

instance : Alternative (StateParser σ) where
  failure := StateParser.failure
  orElse := StateParser.orElse

-- ─── Embedding a pure `Parser` ────────────────────────────────────────────────

/-- Embed a pure `Parser`: results carry the unchanged incoming state. -/
def ofParser {Token : Type u} (p : Parser Token) : StateParser σ Token :=
  fun s input => (p input).map fun (a, rest) => (a, rest, s)

/-- Build a stateful single-token parser from an executable consumer.
The state is passed through unchanged; use `StateParser.tokenOfConsumeUpdate`
to update state on each matched token. -/
def tokenOfConsume {Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8)) (t : Token) :
    StateParser σ Token :=
  ofParser (Parser.tokenOfConsume consume t)

/-- Build a stateful single-token parser that updates state on each matched token. -/
def tokenOfConsumeUpdate {Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8))
    (update : Token → σ → σ) (t : Token) : StateParser σ Token :=
  fun s input =>
    ((consume t input).map fun rest => (t, rest, update t s)).toList

/-- Parse all tokens in `ts` from left to right, threading residual input and state. -/
def tokenList {Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8)) :
    List Token → StateParser σ (List Token)
  | [] => pure []
  | t :: ts => do
      let matched ← tokenOfConsume consume t
      let tail ← tokenList consume ts
      pure (matched :: tail)

/-- Like `tokenList` but updates state via `update` after each matched token. -/
def tokenListUpdate {Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8))
    (update : Token → σ → σ) : List Token → StateParser σ (List Token)
  | [] => pure []
  | t :: ts => do
      let matched ← tokenOfConsumeUpdate consume update t
      let tail ← tokenListUpdate consume update ts
      pure (matched :: tail)

-- ─── State-relational lift ────────────────────────────────────────────────────

/-- Relational reading of a `StateParser` result.
`StateRel p s input a rest s'` holds when `(a, rest, s')` is an admissible
result of running `p` with initial state `s` on `input`. -/
def StateRel (p : StateParser σ α) (s : σ) (input : List UInt8)
    (a : α) (rest : List UInt8) (s' : σ) : Prop :=
  (a, rest, s') ∈ p s input

end StateParser

end Silmaril.Formats.Tokenization
