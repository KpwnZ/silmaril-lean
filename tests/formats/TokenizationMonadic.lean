module

import Silmaril.Formats.Tokenization.MonadicThms
import Silmaril.Formats.Tokenization.StatefulThms
import Silmaril.Formats.Tokenization.MonadicPolyThms
import Silmaril.Formats.Tokenization.StatefulRelThms
meta import Silmaril.Formats.Tokenization.Monadic
meta import Silmaril.Formats.Tokenization.Stateful
meta import Silmaril.Formats.Tokenization.MonadicPoly
meta import Silmaril.Formats.Tokenization.StatefulRel

/-!
## Executable regressions for monadic and stateful tokenization

Demonstrates:
1. **Failure / short-circuit**: a mismatched literal returns no results.
2. **Branch order and duplicates**: `orElse` preserves the order of branches and
   retains duplicates when both branches succeed.
3. **State threading**: `tokenListUpdate` accumulates state over a token sequence.

These are `#eval` checks; each throws an `IO.userError` on failure.
-/

open Silmaril.Formats.Tokenization

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

-- ─── Executable consumer for single-byte literal tokens ───────────────────────

/-- Token alphabet for the regression tests. -/
inductive Tok where | A | B | C deriving DecidableEq

private def tokSpelling : Tok → List UInt8
  | .A => [0x41]
  | .B => [0x42]
  | .C => [0x43]

private def consumeTok : Tok → List UInt8 → Option (List UInt8) :=
  fun t input => consumeLiteral (tokSpelling t) input

-- ─── 1. Failure / short-circuit ───────────────────────────────────────────────

#eval do
  -- Consuming a single token that does not match returns no results.
  let result := Parser.tokenOfConsume consumeTok .A [0x42]
  check "mismatch: tokenOfConsume returns []" (result == [])

  -- tokenList short-circuits at the first failure, returning no results.
  let result2 := Parser.tokenList consumeTok [.A, .B] [0x41, 0x43]
  check "short-circuit: tokenList returns [] on second token mismatch" (result2 == [])

  -- An empty input also returns no results.
  let result3 := Parser.tokenList consumeTok [.A] []
  check "empty input: tokenList returns []" (result3 == [])

  -- Matching the full token list succeeds.
  let result4 := Parser.tokenList consumeTok [.A, .B] [0x41, 0x42, 0x99]
  check "full match: tokenList returns one result with correct residual"
    (result4 == [([Tok.A, Tok.B], [0x99])])

-- ─── 2. Branch order and duplicates ───────────────────────────────────────────

#eval do
  -- `orElse` appends branches: results of the first branch come first.
  let pa : Parser (List UInt8) := Parser.literal [0x41]
  let pb : Parser (List UInt8) := Parser.literal [0x41]  -- same literal, duplicate
  let combined := pa <|> pb
  let input : List UInt8 := [0x41, 0x42]
  let result := combined input
  -- Both branches succeed; both results appear in order.
  check "duplicates: both branches appear" (result.length == 2)
  check "duplicates: first branch first" (result[0]? == some ([0x41], [0x42]))
  check "duplicates: second branch second" (result[1]? == some ([0x41], [0x42]))

  -- Failure branch contributes no results.
  let pf : Parser (List UInt8) := Parser.failure
  let combined2 := pf <|> pa
  let result2 := combined2 input
  check "failure then success: exactly one result" (result2.length == 1)
  check "failure then success: result from second branch"
    (result2[0]? == some ([0x41], [0x42]))

  -- Success then failure: result comes from first branch.
  let combined3 := pa <|> pf
  let result3 := combined3 input
  check "success then failure: exactly one result" (result3.length == 1)

  -- Two non-overlapping branches: results appear in declaration order.
  let pa2 : Parser Tok := Parser.tokenOfConsume consumeTok .A
  let pb2 : Parser Tok := Parser.tokenOfConsume consumeTok .B
  let combined4 := pa2 <|> pb2
  -- input starts with 'A'; only pa2 succeeds.
  let result4 := combined4 [0x41, 0x42]
  check "non-overlapping: only first branch succeeds" (result4 == [(Tok.A, [0x42])])
  -- input starts with 'B'; only pb2 succeeds.
  let result5 := combined4 [0x42, 0x43]
  check "non-overlapping: only second branch succeeds" (result5 == [(Tok.B, [0x43])])

-- ─── 3. State threading ───────────────────────────────────────────────────────

#eval do
  -- Count how many tokens have been consumed.
  let countConsume : Tok → Nat → Nat := fun _ n => n + 1

  -- Empty list: state unchanged, residual = input.
  let r0 := StateParser.tokenListUpdate consumeTok countConsume ([] : List Tok) 0 [0x41]
  check "state threading empty: state = 0" (r0 == [([], [0x41], 0)])

  -- One token: state incremented once.
  let r1 := StateParser.tokenListUpdate consumeTok countConsume [Tok.A] 0 [0x41, 0x42]
  check "state threading one: state = 1" (r1 == [([Tok.A], [0x42], 1)])

  -- Two tokens: state incremented twice, residual is correct.
  let r2 := StateParser.tokenListUpdate consumeTok countConsume [Tok.A, Tok.B] 0
              [0x41, 0x42, 0x99]
  check "state threading two: state = 2" (r2 == [([Tok.A, Tok.B], [0x99], 2)])

  -- Short-circuit: second token fails, no results.
  let r3 := StateParser.tokenListUpdate consumeTok countConsume [Tok.A, Tok.C] 0
              [0x41, 0x42]  -- 0x42 is 'B', not 'C'
  check "state short-circuit: returns []" (r3 == [])

  -- Three tokens: state = 3.
  let r4 := StateParser.tokenListUpdate consumeTok countConsume [Tok.A, Tok.B, Tok.C] 7
              [0x41, 0x42, 0x43]
  check "state threading three from 7: state = 10" (r4 == [([Tok.A, Tok.B, Tok.C], [], 10)])

#eval do
  -- Effect-polymorphic: PrefixParser Option represents a deterministic prefix parser.
  -- Build a step function: given a token, return the token with remaining bytes (Option).
  let stepOpt : Tok → PrefixParser Option Tok :=
    fun t input => (fun rest => (t, rest)) <$> consumeTok t input
  -- Full match succeeds.
  let r := PrefixParser.tokenList stepOpt [Tok.A, Tok.B] [0x41, 0x42, 0x99]
  check "poly tokenList Option: full match" (r == some ([Tok.A, Tok.B], [0x99]))
  -- Mismatch fails fast (returns none).
  let r2 := PrefixParser.tokenList stepOpt [Tok.A, Tok.B] [0x41, 0x43]
  check "poly tokenList Option: mismatch returns none" (r2 == none)

#eval do
  -- Prop composition: TokenListRel for state-changing case
  -- check via tokenListUpdate membership
  let r := StateParser.tokenListUpdate consumeTok (fun _ n => n + 1) [Tok.A, Tok.B] 0 [0x41, 0x42]
  check "TokenListRel state-changing: state = 2" (r == [([Tok.A, Tok.B], [], 2)])

#print axioms Parser.tokenList_sound
#print axioms Parser.tokenList_complete
#print axioms StateParser.tokenList_state_passthrough
#print axioms StateParser.tokenListUpdate_append
#print axioms PrefixParser.tokenList_append
#print axioms tokenListRel_iff_mem_tokenListUpdate

-- `lean --run` requires a `main`; all checks have already run as `#eval` commands above.
public def main : IO Unit := pure ()
