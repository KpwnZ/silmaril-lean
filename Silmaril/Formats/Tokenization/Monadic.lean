module

public import Silmaril.Formats.Tokenization.Defs
public import Silmaril.Formats.Tokenization.Partial

/-!
## Nondeterministic prefix parsers (list monad with residual input)

A `Parser α` maps byte input to an ordered list of `(result, remaining-input)` pairs.
Order is preserved and duplicates are allowed; this is equivalent to
`StateT (List UInt8) List α` made explicit for audibility.

Sequencing is monadic bind. All monad laws hold unconditionally
(`LawfulMonad Parser`, proved in `Silmaril.Proofs.Formats.Tokenization.Monadic`).

`orElse p q` appends `q`'s results after `p`'s, preserving branch order and duplicates.
`tokenOfConsume` bridges the relational `Family` / `Postfix` world to the list monad.
See `Silmaril.Formats.Tokenization.MonadicThms` for the stated theorems.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization

universe u v

/-- Nondeterministic prefix parser over `List UInt8`.
Maps input to all admissible `(result, remaining-input)` pairs in order. -/
def Parser (α : Type u) : Type u := List UInt8 → List (α × List UInt8)

namespace Parser

variable {α β : Type u}

protected def pure (a : α) : Parser α := fun input => [(a, input)]

/-- Monadic bind: for every `(a, rest)` from `p input`, collect all results of
`f a rest`. Branch order reflects the order of `p input`. -/
protected def bind (p : Parser α) (f : α → Parser β) : Parser β :=
  fun input => (p input).flatMap fun (a, rest) => f a rest

instance : Monad Parser where
  pure := Parser.pure
  bind := Parser.bind

/-- Failure: no admissible parses. -/
def failure : Parser α := fun _ => []

/-- Ordered nondeterministic choice. All results of `p` precede all results of `q`.
Duplicates from either branch are preserved. -/
def orElse (p : Parser α) (q : Unit → Parser α) : Parser α :=
  fun input => p input ++ q () input

instance : Alternative Parser where
  failure := Parser.failure
  orElse := Parser.orElse

/-- Parse the exact bytes `spelling` as a prefix; fail if the input is too short
or begins with different bytes. Returns `(spelling, residual)` on success. -/
def literal (spelling : List UInt8) : Parser (List UInt8) :=
  fun input =>
    if spelling.isPrefixOf input
    then [(spelling, input.drop spelling.length)]
    else []

/-- Build a single-token parser from an executable consumer.
`consume t input = some rest` ↦ the single result `(t, rest)`;
`consume t input = none`     ↦ no results (failure). -/
def tokenOfConsume {Token : Type v}
    (consume : Token → List UInt8 → Option (List UInt8)) (t : Token) : Parser Token :=
  fun input => ((consume t input).map fun rest => (t, rest)).toList

/-- Parse all tokens in `ts` from left to right, threading the residual input.
Nondeterministically fails as soon as any `consume ti` returns `none`.
Returns `(ts, residual)` on success. -/
def tokenList {Token : Type v}
    (consume : Token → List UInt8 → Option (List UInt8)) : List Token → Parser (List Token)
  | [] => pure []
  | t :: ts => do
      let matched ← tokenOfConsume consume t
      let tail ← tokenList consume ts
      pure (matched :: tail)

end Parser

end Silmaril.Formats.Tokenization
