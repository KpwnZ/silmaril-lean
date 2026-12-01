module

import Silmaril.Formats.JsonDemo.KParser.Defs
meta import Silmaril.Formats.JsonDemo.KParser.Defs

open Silmaril.Formats.JsonDemo
open Silmaril (KBytes)

/-! Differential and regression tests for the KBytes JSON lexer and parser.

Coverage:
* Differential: `kparseBytes bs == parse bs` for every example below.
* Lexer spans: each `KToken.span` matches the exact byte range consumed.
* Unicode: multi-byte UTF-8, surrogate pairs, lone surrogates.
* Malformed: invalid literal, number, escape, UTF-8, lone surrogate.
* Trailing whitespace / mixed whitespace offsets.
* Kernel examples: closed `rfl` proofs checked by the kernel reducer.
* Grammar: empty arrays/objects, nested structures, duplicate keys.
-/

private def bs (text : String) : List UInt8 := text.toUTF8.data.toList

-- ---------------------------------------------------------------------------
-- Helpers
-- ---------------------------------------------------------------------------

/-- Both parsers agree on a valid input. -/
private def lexerAgrees (input : List UInt8) : Bool :=
  match parse input, kparseBytes input with
  | .ok v1,    .ok v2    => v1 == v2
  | .error e1, .error e2 => e1 == e2
  | _,         _         => false

/-- The KBytes lexer returns the same error as the list lexer. -/
private def klexAgrees (input : List UInt8) : Bool :=
  match lex input, klexBytes input with
  | .ok l,    .ok kl   =>
    l.tokens.map (fun t => (t.kind, t.offset)) ==
      kl.tokens.toList.map (fun t => (t.kind, t.start)) &&
    l.endOffset == kl.endOffset
  | .error e1, .error e2 => e1 == e2
  | _,          _         => false

/-- The span stop of each token lies at or before the start of the next token. -/
private def spansContiguous (input : List UInt8) : Bool :=
  match klexBytes input with
  | .error _ => true   -- errors are tested separately
  | .ok kl   =>
    let ts := kl.tokens.toList
    ts.zip ts.tail |>.all fun (a, b) => a.stop ≤ b.start

-- ---------------------------------------------------------------------------
-- Closed kernel examples (rfl)
-- ---------------------------------------------------------------------------

-- null
example : kparseBytes [0x6E, 0x75, 0x6C, 0x6C] = .ok .null := rfl

-- "¢" is 0xC2 0xA2 (2-byte UTF-8)
example : kparseBytes [0x22, 0xC2, 0xA2, 0x22] = .ok (.string "¢") := rfl

-- Trailing input after complete value
example : kparseBytes [0x5B, 0x5D, 0x7B, 0x7D] =
    .error (.syntax ⟨.trailingInput, 2⟩) := rfl

-- ---------------------------------------------------------------------------
-- Differential: list parser vs. KBytes parser
-- ---------------------------------------------------------------------------

-- Primitive values
#guard lexerAgrees (bs "null")
#guard lexerAgrees (bs "true")
#guard lexerAgrees (bs "false")
#guard lexerAgrees (bs "\"\"")
#guard lexerAgrees (bs "-0")
#guard lexerAgrees (bs "1e-2")

-- Whitespace varieties
#guard lexerAgrees (bs " null ")
#guard lexerAgrees (bs "\tnull\r\n")
#guard lexerAgrees (bs "  \t\r\n  true  ")

-- Nested structures
#guard lexerAgrees (bs "[true, null, {}, [1, -0.25E+03]]")
#guard lexerAgrees (bs "{\"a\":0,\"\\u0061\":1,\"a\":2}")

-- Unicode scalars
#guard lexerAgrees (bs "\"é € 😀\"")
#guard lexerAgrees (bs "\"\\u00e9 \\u20AC \\uD83d\\uDE00\"")

-- Surrogate pair in string
#guard lexerAgrees (bs "\"\\uD800\\uDC00\\uDBFF\\uDFFF\"")

-- Multi-byte UTF-8 at U+0080, U+0800, U+10FFFF
#guard lexerAgrees [0x22, 0xC2, 0x80, 0xE0, 0xA0, 0x80, 0xF4, 0x8F, 0xBF, 0xBF, 0x22]

-- U+FEFF (BOM in string is valid)
#guard lexerAgrees [0x22, 0xEF, 0xBB, 0xBF, 0x22]

-- ---------------------------------------------------------------------------
-- Span exactness: contiguous non-overlapping token spans
-- ---------------------------------------------------------------------------

#guard spansContiguous (bs "null")
#guard spansContiguous (bs " \t[ \"é\", -0E+00 ]\r\n")
#guard spansContiguous (bs "{\"b\":[true, null, {}, [1,-0.25E+03]],\"a\":[]}")
#guard spansContiguous (bs "\"\\uD800\\uDC00\"")

-- ---------------------------------------------------------------------------
-- Span values: exact start and stop for concrete inputs
-- ---------------------------------------------------------------------------

-- " \t[ \"é\", -0E+00 ]\r\n"
-- UTF-8 layout (20 bytes total):
--   0:sp 1:tab 2:[ 3:sp 4:" 5:0xC3 6:0xA9 7:" 8:, 9:sp
--   10:- 11:0 12:E 13:+ 14:0 15:0 16:sp 17:] 18:CR 19:LF
-- Significant tokens: [ ⟨2,1⟩  "é" ⟨4,4⟩  , ⟨8,1⟩  -0E+00 ⟨10,6⟩  ] ⟨17,1⟩
#guard
  match klexBytes (bs " \t[ \"é\", -0E+00 ]\r\n") with
  | .error _ => false
  | .ok kl   =>
    match kl.tokens.toList with
    | [t0, t1, t2, t3, t4] =>
      t0.span == ⟨2,  1⟩ &&   -- [  (pos 2..3)
      t1.span == ⟨4,  4⟩ &&   -- "é" (pos 4..8: quote, 2×UTF-8, quote)
      t2.span == ⟨8,  1⟩ &&   -- ,  (pos 8..9)
      t3.span == ⟨10, 6⟩ &&   -- -0E+00 (pos 10..16)
      t4.span == ⟨17, 1⟩ &&   -- ]  (pos 17..18)
      kl.endOffset == 20
    | _ => false

-- "true" at start
#guard
  match klexBytes (bs "true") with
  | .error _ => false
  | .ok kl   =>
    kl.tokens.toList == [⟨.bool true, ⟨0, 4⟩⟩] && kl.endOffset == 4

-- ---------------------------------------------------------------------------
-- Lexer differential: agreement on offsets and kinds
-- ---------------------------------------------------------------------------

#guard klexAgrees (bs "null")
#guard klexAgrees (bs " \t[ \"é\", -0E+00 ]\r\n")
#guard klexAgrees (bs "{\"a\":0,\"b\":[true,false]}")
#guard klexAgrees (bs "\"\\u0000\"")
#guard klexAgrees [0x22, 0xC2, 0xA2, 0x22]  -- "¢"

-- ---------------------------------------------------------------------------
-- Error differential: same error from both lexers
-- ---------------------------------------------------------------------------

-- Invalid literal
#guard lexerAgrees (bs "nul")
#guard lexerAgrees (bs "falsE")
-- Invalid token boundary
#guard lexerAgrees (bs "truefalse")
#guard lexerAgrees (bs "1x")
-- Invalid number
#guard lexerAgrees (bs "-")
#guard lexerAgrees (bs "01")
#guard lexerAgrees (bs "-01")
#guard lexerAgrees (bs "1.")
#guard lexerAgrees (bs "1.e2")
#guard lexerAgrees (bs "1e")
#guard lexerAgrees (bs "1e+]")
-- Unexpected byte
#guard lexerAgrees (bs "+1")
#guard lexerAgrees (bs ".5")
#guard lexerAgrees (bs "NaN")
#guard lexerAgrees (bs "TRUE")
-- Unexpected non-whitespace byte (C2 A0 = NBSP)
#guard lexerAgrees [0xC2, 0xA0]
-- Invalid UTF-8 inside string
#guard lexerAgrees [0x22, 0x80, 0x22]
#guard lexerAgrees [0x22, 0xC0, 0xAF, 0x22]
#guard lexerAgrees [0x22, 0xE0, 0x80, 0xAF, 0x22]
#guard lexerAgrees [0x22, 0xED, 0xA0, 0x80, 0x22]
#guard lexerAgrees [0x22, 0xF4, 0x90, 0x80, 0x80, 0x22]
#guard lexerAgrees [0x22, 0xC2, 0x22]  -- truncated 2-byte sequence
#guard lexerAgrees [0x22, 0xF0, 0x90, 0x80]  -- truncated 4-byte (no closing quote)
-- Unescaped control inside string
#guard lexerAgrees [0x22, 0xC2, 0xA2, 0x1F, 0x22]
-- Unterminated string
#guard lexerAgrees (bs "\"abc")
-- Bad escapes
#guard lexerAgrees (bs "\"\\\"")
#guard lexerAgrees (bs "\"\\x20\"")
-- Bad unicode escapes
#guard lexerAgrees (bs "\"\\u12X4\"")
#guard lexerAgrees (bs "\"\\u12")
-- Unpaired surrogates
#guard lexerAgrees (bs "\"\\uD800\"")
#guard lexerAgrees (bs "\"\\uDC00\\uD800\"")
#guard lexerAgrees (bs "\"\\uD800\\u0041\"")
-- Trailing whitespace after valid token
#guard lexerAgrees (bs "null /* comment */")
-- Zero-length input
#guard lexerAgrees []

-- ---------------------------------------------------------------------------
-- Grammar: KTokens path agrees with list path on structural inputs
-- ---------------------------------------------------------------------------

#guard lexerAgrees (bs "[]")
#guard lexerAgrees (bs "{}")
#guard lexerAgrees (bs "[1,[2,[3]]]")
#guard lexerAgrees (bs "{\"k\":{\"k\":[null]}}")

-- Grammar errors
#guard lexerAgrees (bs "[")
#guard lexerAgrees (bs "[1,")
#guard lexerAgrees (bs "{\"k\"}")
#guard lexerAgrees (bs "{\"k\":}")
#guard lexerAgrees (bs "null null")

-- ---------------------------------------------------------------------------
-- Malformed offsets: trailing whitespace and mixed runs
-- ---------------------------------------------------------------------------

-- Trailing whitespace moves endOffset but leaves token spans unchanged.
#guard klexAgrees (bs "null   ")
#guard klexAgrees (bs "true\t\r\n")

-- A value surrounded by whitespace: token span starts after leading whitespace.
-- "   42   " : positions 0-2 are spaces, 3-4 are '4','2', 5-7 are spaces.
#guard
  match klexBytes (bs "   42   ") with
  | .error _ => false
  | .ok kl   =>
    match kl.tokens.toList with
    | [t] => t.span == ⟨3, 2⟩ && kl.endOffset == 8
    | _   => false

end
