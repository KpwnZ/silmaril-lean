module

public import Silmaril.Languages.Rust.Syntax.ExternBlock

/-! # Scoped ABI spelling decoding for Rust extern blocks -/

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Printable ASCII code points in the extern ABI spelling fragment. -/
def ExternAbiPrintable (n : Nat) : Prop := 32 ≤ n ∧ n ≤ 126

instance (n : Nat) : Decidable (ExternAbiPrintable n) :=
  inferInstanceAs (Decidable (32 ≤ n ∧ n ≤ 126))

/-- The numeric value of a hexadecimal digit. Callers check the digit class. -/
def externAbiHexValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

/-- Two hexadecimal digits specifying one printable ASCII character. -/
def ExternAbiHexChar (hi lo out : Char) : Prop :=
  let value := externAbiHexValue hi * 16 + externAbiHexValue lo
  hi.isHexDigit ∧ lo.isHexDigit ∧ ExternAbiPrintable value ∧ Char.ofNat value = out

private def decodeHexChar (hi lo : Char) : Option Char :=
  let value := externAbiHexValue hi * 16 + externAbiHexValue lo
  if hi.isHexDigit && lo.isHexDigit && decide (ExternAbiPrintable value) then
    some (Char.ofNat value)
  else none

/-- The ordinary payload, including its closing quote. Each escape writes
exactly two hexadecimal digits and decodes to printable ASCII. -/
inductive ExternAbiOrdinaryPayload : List Char → List Char → Prop where
  | close : ExternAbiOrdinaryPayload ['"'] []
  | plain {c : Char} {written decoded : List Char}
      (printable : ExternAbiPrintable c.toNat) (notQuote : c ≠ '"') (notEscape : c ≠ '\\')
      (tail : ExternAbiOrdinaryPayload written decoded) :
      ExternAbiOrdinaryPayload (c :: written) (c :: decoded)
  | hex {hi lo out : Char} {written decoded : List Char}
      (digit : ExternAbiHexChar hi lo out) (tail : ExternAbiOrdinaryPayload written decoded) :
      ExternAbiOrdinaryPayload ('\\' :: 'x' :: hi :: lo :: written) (out :: decoded)
  | unicode {hi lo out : Char} {written decoded : List Char}
      (digit : ExternAbiHexChar hi lo out) (tail : ExternAbiOrdinaryPayload written decoded) :
      ExternAbiOrdinaryPayload ('\\' :: 'u' :: '{' :: hi :: lo :: '}' :: written) (out :: decoded)

private def decodeOrdinaryPayload : List Char → Option (List Char)
  | ['"'] => some []
  | '\\' :: 'x' :: hi :: lo :: rest => do
    let c ← decodeHexChar hi lo
    return c :: (← decodeOrdinaryPayload rest)
  | '\\' :: 'u' :: '{' :: hi :: lo :: '}' :: rest => do
    let c ← decodeHexChar hi lo
    return c :: (← decodeOrdinaryPayload rest)
  | c :: rest =>
    if ExternAbiPrintable c.toNat ∧ c ≠ '"' ∧ c ≠ '\\' then
      (decodeOrdinaryPayload rest).map (c :: ·)
    else none
  | [] => none

/-- A raw payload preserves each printable character verbatim, except the
closing quote, which must be followed by exactly the opening hash count. -/
inductive ExternAbiRawPayload (hashes : Nat) : List Char → List Char → Prop where
  | close : ExternAbiRawPayload hashes ('"' :: List.replicate hashes '#') []
  | plain {c : Char} {written decoded : List Char}
      (printable : ExternAbiPrintable c.toNat) (notQuote : c ≠ '"')
      (tail : ExternAbiRawPayload hashes written decoded) :
      ExternAbiRawPayload hashes (c :: written) (c :: decoded)

private def decodeRawPayload (hashes : Nat) : List Char → Option (List Char)
  | '"' :: rest => if rest = List.replicate hashes '#' then some [] else none
  | c :: rest =>
    if ExternAbiPrintable c.toNat then (decodeRawPayload hashes rest).map (c :: ·) else none
  | [] => none

/-- The raw opening delimiter after `r`, counted from zero. -/
inductive ExternAbiRawOpening : Nat → List Char → List Char → Prop where
  | hash {hashes : Nat} {written decoded : List Char}
      (rest : ExternAbiRawOpening (hashes + 1) written decoded) :
      ExternAbiRawOpening hashes ('#' :: written) decoded
  | quote {hashes : Nat} {written decoded : List Char} (bounded : hashes ≤ 255)
      (body : ExternAbiRawPayload hashes written decoded) :
      ExternAbiRawOpening hashes ('"' :: written) decoded

private def decodeRawOpening (hashes : Nat) : List Char → Option (List Char)
  | '#' :: rest => decodeRawOpening (hashes + 1) rest
  | '"' :: rest => if hashes ≤ 255 then decodeRawPayload hashes rest else none
  | _ => none

/-- Exact correspondence between a whole ABI spelling and the decoded
string in the bounded fragment. Delimiters and escapes live in the written
spelling. The decoded value does not replace the AST's literal token. -/
inductive ExternAbiDecoded : List Char → String → Prop where
  | ordinary {written decoded : List Char} (body : ExternAbiOrdinaryPayload written decoded) :
      ExternAbiDecoded ('"' :: written) (String.ofList decoded)
  | raw {written decoded : List Char} (opening : ExternAbiRawOpening 0 written decoded) :
      ExternAbiDecoded ('r' :: written) (String.ofList decoded)

private def decodeAbiChars : List Char → Option String
  | '"' :: rest => (decodeOrdinaryPayload rest).map String.ofList
  | 'r' :: rest => (decodeRawOpening 0 rest).map String.ofList
  | _ => none

/-- Decode ordinary printable ASCII, including two-digit `\xNN` and
`\u{NN}` escapes that produce printable ASCII, or a printable ASCII raw
payload without interior quotes. The whole spelling must match. -/
def decodeExternAbiSpelling (spelling : String) : Option String :=
  decodeAbiChars spelling.toList

private def variadicAbiNames : List String := ["C", "C-unwind", "cdecl", "cdecl-unwind"]

/-- Eligibility in this extern declaration profile. The omission denotes the
C default. An explicit token must decode to one of the four listed names. -/
def ExternAbiVariadic : Option ExternAbi → Prop
  | none => True
  | some abi => ∃ name, ExternAbiDecoded abi.spelling.toList name ∧ name ∈ variadicAbiNames

/-- Test the ABI spelling policy for variadic declarations. ABI decoding or
eligibility does not affect a nonvariadic member. -/
def supportsForeignVariadicAbi : Option ExternAbi → Bool
  | none => true
  | some abi => (decodeExternAbiSpelling abi.spelling).any (variadicAbiNames.contains ·)

end Silmaril.Languages.Rust.Grammar
