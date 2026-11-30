module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Abi
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Abi

public section

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

private theorem decodeHexChar_iff {hi lo out : Char} :
    decodeHexChar hi lo = some out ↔ ExternAbiHexChar hi lo out := by
  simp [decodeHexChar, ExternAbiHexChar, Bool.and_eq_true, and_assoc]

private theorem decodeOrdinaryPayload_sound {written decoded : List Char}
    (h : decodeOrdinaryPayload written = some decoded) :
    ExternAbiOrdinaryPayload written decoded := by
  unfold decodeOrdinaryPayload at h
  split at h
  · cases h; exact .close
  · rename_i hi lo rest
    cases hex : decodeHexChar hi lo with
    | none => simp [hex, bind, Option.bind] at h
    | some c =>
      cases tail : decodeOrdinaryPayload rest with
      | none => simp [hex, tail, bind, Option.bind] at h
      | some body =>
        simp only [hex, tail, bind, Option.bind] at h
        cases h
        exact .hex (decodeHexChar_iff.mp hex) (decodeOrdinaryPayload_sound tail)
  · rename_i hi lo rest
    cases hex : decodeHexChar hi lo with
    | none => simp [hex, bind, Option.bind] at h
    | some c =>
      cases tail : decodeOrdinaryPayload rest with
      | none => simp [hex, tail, bind, Option.bind] at h
      | some body =>
        simp only [hex, tail, bind, Option.bind] at h
        cases h
        exact .unicode (decodeHexChar_iff.mp hex) (decodeOrdinaryPayload_sound tail)
  · rename_i c rest _ _ _
    split at h
    · rename_i plain
      cases tail : decodeOrdinaryPayload rest with
      | none => simp [tail] at h
      | some body =>
        simp only [tail, Option.map] at h
        cases h
        exact .plain plain.1 plain.2.1 plain.2.2 (decodeOrdinaryPayload_sound tail)
    · contradiction
  · contradiction
termination_by written.length

private theorem decodeOrdinaryPayload_complete {written decoded : List Char}
    (h : ExternAbiOrdinaryPayload written decoded) :
    decodeOrdinaryPayload written = some decoded := by
  induction h with
  | close => rfl
  | plain printable notQuote notEscape _ ih =>
    simp [decodeOrdinaryPayload, printable, notQuote, notEscape, ih]
  | hex digit _ ih =>
    simp [decodeOrdinaryPayload, decodeHexChar_iff.mpr digit, ih, bind, Option.bind]
  | unicode digit _ ih =>
    simp [decodeOrdinaryPayload, decodeHexChar_iff.mpr digit, ih, bind, Option.bind]

private theorem decodeRawPayload_sound {hashes : Nat} {written decoded : List Char}
    (h : decodeRawPayload hashes written = some decoded) :
    ExternAbiRawPayload hashes written decoded := by
  unfold decodeRawPayload at h
  split at h
  · split at h
    · rename_i closing
      cases h
      rw [closing]
      exact .close
    · contradiction
  · rename_i c rest notQuote
    split at h
    · rename_i printable
      cases tail : decodeRawPayload hashes rest with
      | none => simp [tail] at h
      | some body =>
        simp only [tail, Option.map] at h
        cases h
        exact .plain printable notQuote (decodeRawPayload_sound tail)
    · contradiction
  · contradiction
termination_by written.length

private theorem decodeRawPayload_complete {hashes : Nat} {written decoded : List Char}
    (h : ExternAbiRawPayload hashes written decoded) :
    decodeRawPayload hashes written = some decoded := by
  induction h with
  | close => simp [decodeRawPayload]
  | plain printable _ _ ih => simp [decodeRawPayload, printable, ih]

private theorem decodeRawOpening_sound {hashes : Nat} {written decoded : List Char}
    (h : decodeRawOpening hashes written = some decoded) :
    ExternAbiRawOpening hashes written decoded := by
  unfold decodeRawOpening at h
  split at h
  · exact .hash (decodeRawOpening_sound h)
  · split at h
    · rename_i bounded
      exact .quote bounded (decodeRawPayload_sound h)
    · contradiction
  · contradiction
termination_by written.length

private theorem decodeRawOpening_complete {hashes : Nat} {written decoded : List Char}
    (h : ExternAbiRawOpening hashes written decoded) :
    decodeRawOpening hashes written = some decoded := by
  induction h with
  | hash _ ih => simpa [decodeRawOpening] using ih
  | quote bounded body => simp [decodeRawOpening, bounded, decodeRawPayload_complete body]

private theorem decodeAbiChars_iff {written : List Char} {decoded : String} :
    decodeAbiChars written = some decoded ↔ ExternAbiDecoded written decoded := by
  constructor
  · intro h
    unfold decodeAbiChars at h
    split at h
    · rename_i rest
      cases parsed : decodeOrdinaryPayload rest with
      | none => simp [parsed] at h
      | some body =>
        simp only [parsed, Option.map] at h
        cases h
        exact .ordinary (decodeOrdinaryPayload_sound parsed)
    · rename_i rest
      cases parsed : decodeRawOpening 0 rest with
      | none => simp [parsed] at h
      | some body =>
        simp only [parsed, Option.map] at h
        cases h
        exact .raw (decodeRawOpening_sound parsed)
    · contradiction
  · intro h
    cases h with
    | ordinary body => simp [decodeAbiChars, decodeOrdinaryPayload_complete body]
    | raw opening => simp [decodeAbiChars, decodeRawOpening_complete opening]

theorem decodeExternAbiSpelling_iff {spelling decoded : String} :
    decodeExternAbiSpelling spelling = some decoded ↔ ExternAbiDecoded spelling.toList decoded :=
  decodeAbiChars_iff

theorem supportsForeignVariadicAbi_iff {abi : Option ExternAbi} :
    supportsForeignVariadicAbi abi = true ↔ ExternAbiVariadic abi := by
  cases abi with
  | none => simp [supportsForeignVariadicAbi, ExternAbiVariadic]
  | some abi =>
    simp only [supportsForeignVariadicAbi, ExternAbiVariadic, ← decodeExternAbiSpelling_iff]
    cases decodeExternAbiSpelling abi.spelling <;> simp [Option.any]

end Silmaril.Proofs.Languages.Rust.Grammar
