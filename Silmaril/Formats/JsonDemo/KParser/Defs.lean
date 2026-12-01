module

public import Silmaril.Formats.JsonDemo.Defs
public import Silmaril.Formats.JsonDemo.KLexer.Defs

/-! KTokens-based grammar parser for RFC 8259 JSON.

The parser traverses a `KTokens KToken` sequence using a lightweight cursor
that holds an index and advances one position per consumed token.  The grammar
and error types are identical to those in `JsonDemo.Defs`; the entry point
produces the same `Value` / `Error` result.

`KTokenCursor` replaces the `List Token` input of `JsonDemo.Internal`.
`KTokens.get?` gives O(log n) random access to any position, so the cursor
keeps only the index — no list splitting or concatenation occurs during
traversal.

Span lane note: `KToken.span` travels with every token; callers that need the
byte range of a parsed sub-tree can record the cursor index before and after
each sub-parse and slice `KLexed.tokens` for the covered span subsequence. -/

@[expose] public section

namespace Silmaril.Formats.JsonDemo

open Silmaril

-- ---------------------------------------------------------------------------
-- KTokens cursor
-- ---------------------------------------------------------------------------

/-- A read cursor over a `KTokens KToken` sequence. -/
structure KTokenCursor where
  tokens : KTokens KToken
  /-- Index of the next token to consume, in `[0, tokens.size]`. -/
  offset : Nat
  deriving BEq, Repr

namespace KTokenCursor

/-- Peek at the token at `offset`, or `none` at the end of the sequence. -/
def peek (c : KTokenCursor) : Option KToken := c.tokens.get? c.offset

/-- Advance past one token. -/
def advance (c : KTokenCursor) : KTokenCursor := { c with offset := c.offset + 1 }

end KTokenCursor

-- ---------------------------------------------------------------------------
-- Grammar parser (KTokens version)
-- ---------------------------------------------------------------------------

namespace KInternal

def syntaxFail {α : Type} (endOffset : Nat) (c : KTokenCursor)
    (kind : SyntaxErrorKind) : Except SyntaxError α :=
  .error ⟨kind, (c.peek.map KToken.start).getD endOffset⟩

mutual
  def readValue (endOffset : Nat) : Nat → KTokenCursor →
      Except SyntaxError (Value × KTokenCursor)
    | 0, c => syntaxFail endOffset c .fuelExhausted
    | fuel + 1, c => match c.peek with
      | some ⟨.null,       _⟩ => .ok (.null,         c.advance)
      | some ⟨.bool b,     _⟩ => .ok (.bool b,       c.advance)
      | some ⟨.string s,   _⟩ => .ok (.string s,     c.advance)
      | some ⟨.number n,   _⟩ => .ok (.number n,     c.advance)
      | some ⟨.arrayOpen,  _⟩ =>
        match c.advance.peek with
        | some ⟨.arrayClose, _⟩ => .ok (.array [], c.advance.advance)
        | _                      => do
          let (items, rest) ← readItems endOffset fuel c.advance []
          pure (.array items, rest)
      | some ⟨.objectOpen, _⟩ =>
        match c.advance.peek with
        | some ⟨.objectClose, _⟩ => .ok (.object [], c.advance.advance)
        | _                        => do
          let (members, rest) ← readMembers endOffset fuel c.advance []
          pure (.object members, rest)
      | _ => syntaxFail endOffset c .expectedValue

  def readItems (endOffset : Nat) : Nat → KTokenCursor → List Value →
      Except SyntaxError (List Value × KTokenCursor)
    | 0, c, _     => syntaxFail endOffset c .fuelExhausted
    | fuel + 1, c, items => do
      let (value, rest) ← readValue endOffset fuel c
      let items := value :: items
      match rest.peek with
      | some ⟨.arrayClose, _⟩ => pure (items.reverse, rest.advance)
      | some ⟨.comma, _⟩      => readItems endOffset fuel rest.advance items
      | _                      => syntaxFail endOffset rest .expectedArraySeparator

  def readMembers (endOffset : Nat) :
      Nat → KTokenCursor → List (String × Value) →
      Except SyntaxError (List (String × Value) × KTokenCursor)
    | 0, c, _      => syntaxFail endOffset c .fuelExhausted
    | fuel + 1, c, members => do
      let (key, rest) ← match c.peek with
        | some ⟨.string key, _⟩ => pure (key, c.advance)
        | _                      => syntaxFail endOffset c .expectedObjectKey
      let rest ← match rest.peek with
        | some ⟨.colon, _⟩ => pure rest.advance
        | _                 => syntaxFail endOffset rest .expectedColon
      let (value, rest) ← readValue endOffset fuel rest
      let members := (key, value) :: members
      match rest.peek with
      | some ⟨.objectClose, _⟩ => pure (members.reverse, rest.advance)
      | some ⟨.comma, _⟩       => readMembers endOffset fuel rest.advance members
      | _                       => syntaxFail endOffset rest .expectedObjectSeparator
end

end KInternal

-- ---------------------------------------------------------------------------
-- Public entry points
-- ---------------------------------------------------------------------------

/-- Parse one JSON value from a `KLexed` token sequence.  Tokens carry their
byte spans; the grammar only inspects token kinds and decoded payloads. -/
def kParseTokens (input : KLexed) : Except SyntaxError Value := do
  let c : KTokenCursor := ⟨input.tokens, 0⟩
  let (value, rest) ← KInternal.readValue input.endOffset
      (2 * input.tokens.size + 1) c
  match rest.peek with
  | none => pure value
  | _    => KInternal.syntaxFail input.endOffset rest .trailingInput

/-- Lex a `KBytes` buffer and parse one complete JSON value.
Lexical errors take precedence; the grammar runs only on a successful lex. -/
def kparse (kbytes : KBytes) : Except Error Value := do
  let tokens ← (klex kbytes).mapError Error.lex
  (kParseTokens tokens).mapError Error.syntax

/-- Convenience wrapper: parse a `List UInt8` via the KBytes path. -/
def kparseBytes (bytes : List UInt8) : Except Error Value :=
  kparse (KBytes.leaf bytes.length (KBytes.leVal bytes))

end Silmaril.Formats.JsonDemo

end
