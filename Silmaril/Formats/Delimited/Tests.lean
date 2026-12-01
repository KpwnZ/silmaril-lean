module

import Silmaril.Formats.Delimited.Thms

/-! Kernel-checked examples for the four delimited-text presets and their failure edges.
Every `example` is closed by `rfl`, so the kernel evaluates the reader. -/

namespace Silmaril.Formats.Delimited.Tests

open Silmaril.Formats.Delimited

/-- The UTF-8 bytes of a string literal. -/
private def bs (text : String) : List UInt8 := text.toUTF8.data.toList

private def rows (cfg : Config) (text : String) := parseRows cfg (bs text)

/-! ## Empty input: zero records in every configuration -/

example : parse .csv [] = .ok [] := rfl
example : parse .csvLiteral [] = .ok [] := rfl
example : parse .tsv [] = .ok [] := rfl
example : parse .tsvQuoted [] = .ok [] := rfl

/-! ## Separators: LF, CR LF, mixed, no phantom record, missing final separator -/

example : parse .csv (bs "a,b\n") = .ok [⟨0, 0, [bs "a", bs "b"], .lf⟩] := rfl
example : parse .tsv (bs "a\tb\r\n") = .ok [⟨0, 0, [bs "a", bs "b"], .crlf⟩] := rfl
example : parse .csvLiteral (bs "a\nb\r\nc") =
    .ok [⟨0, 0, [bs "a"], .lf⟩, ⟨1, 2, [bs "b"], .crlf⟩, ⟨2, 5, [bs "c"], .eof⟩] := rfl
example : parse .tsvQuoted (bs "a") = .ok [⟨0, 0, [bs "a"], .eof⟩] := rfl

-- A lone CR is an error at the CR, mid-input or at end of input, in every configuration.
example : parse .csv (bs "a\rb") = .error ⟨.loneCR, 1, 0⟩ := rfl
example : parse .csvLiteral (bs "a\n\r") = .error ⟨.loneCR, 2, 1⟩ := rfl
example : parse .tsv (bs "a\t\rb") = .error ⟨.loneCR, 2, 0⟩ := rfl
example : parse .tsvQuoted (bs "\"a\"\r") = .error ⟨.loneCR, 3, 0⟩ := rfl

/-! ## Blank lines, empty fields and trailing fields -/

example : parse .csv (bs "a\n\nb") =
    .ok [⟨0, 0, [bs "a"], .lf⟩, ⟨1, 2, [[]], .lf⟩, ⟨2, 3, [bs "b"], .eof⟩] := rfl
example : parse .tsv (bs "\r\n") = .ok [⟨0, 0, [[]], .crlf⟩] := rfl
-- Skipped blank lines (LF or CR LF) get no record index; a trailing blank line is dropped too.
example : parse { Config.csv with skipBlankLines := true } (bs "a\n\r\nb\n\n") =
    .ok [⟨0, 0, [bs "a"], .lf⟩, ⟨1, 4, [bs "b"], .lf⟩] := rfl
-- A quoted empty field is not a blank line.
example : parse { Config.csv with skipBlankLines := true } (bs "\"\"\n") =
    .ok [⟨0, 0, [[]], .lf⟩] := rfl
-- A lone delimiter is not blank: it separates two empty fields.
example : rows { Config.tsv with skipBlankLines := true } "\t\n" = .ok [[[], []]] := rfl
example : rows .csv "a,,b," = .ok [[bs "a", [], bs "b", []]] := rfl
example : rows .csvLiteral ",\n" = .ok [[[], []]] := rfl
example : rows .tsvQuoted "a\t\"\"\t" = .ok [[bs "a", [], []]] := rfl

/-! ## Row width -/

example : rows .csv "a,b\nc\n" = .ok [[bs "a", bs "b"], [bs "c"]] := rfl
example : parse { Config.csv with rowWidth := .uniform } (bs "a,b\nc\n") =
    .error ⟨.widthMismatch 2 1, 4, 1⟩ := rfl
example : rows { Config.tsv with rowWidth := .uniform } "a\tb\nc\td" =
    .ok [[bs "a", bs "b"], [bs "c", bs "d"]] := rfl
-- Skipped blank lines are not width-checked; kept blank lines have width 1.
example : rows { Config.tsv with rowWidth := .uniform, skipBlankLines := true } "a\tb\n\nc\td\n" =
    .ok [[bs "a", bs "b"], [bs "c", bs "d"]] := rfl
example : parse { Config.tsv with rowWidth := .uniform } (bs "a\tb\n\n") =
    .error ⟨.widthMismatch 2 1, 4, 1⟩ := rfl

/-! ## Double-quoted variants (`csv`, `tsvQuoted`) -/

-- Delimiter and doubled quote inside quotes.
example : rows .csv "\"a,b\",\"x\"\"y\"\n" = .ok [[bs "a,b", bs "x\"y"]] := rfl
example : rows .tsvQuoted "\"a\tb\"\t\"\"\"\"\n" = .ok [[bs "a\tb", bs "\""]] := rfl
-- LF and CR LF inside quotes are data and do not end the record.
example : parse .csv (bs "\"a\nb\"\r\nc") =
    .ok [⟨0, 0, [bs "a\nb"], .crlf⟩, ⟨1, 7, [bs "c"], .eof⟩] := rfl
example : rows .tsvQuoted "\"a\r\nb\"\tc" = .ok [[bs "a\r\nb", bs "c"]] := rfl
-- A lone CR inside quotes is data too.
example : rows .csv "\"a\rb\"" = .ok [[bs "a\rb"]] := rfl
-- A quote is special only at the start of a field.
example : rows .csv "a\"b,c\"" = .ok [[bs "a\"b", bs "c\""]] := rfl
-- After the closing quote: delimiter, LF, CR LF or end of input; anything else fails there.
example : parse .csv (bs "\"a\"b") = .error ⟨.afterClosingQuote, 3, 0⟩ := rfl
example : parse .tsvQuoted (bs "x\n\"a\" \t") = .error ⟨.afterClosingQuote, 5, 1⟩ := rfl
-- A comma after a closing quote is data-adjacent garbage in TSV.
example : parse .tsvQuoted (bs "\"a\",b") = .error ⟨.afterClosingQuote, 3, 0⟩ := rfl
-- End of input inside quotes fails at the opening quote.
example : parse .csv (bs "x,\"ab") = .error ⟨.unterminatedQuote, 2, 0⟩ := rfl
example : parse .tsvQuoted (bs "a\n\"b\nc\"\"") = .error ⟨.unterminatedQuote, 2, 1⟩ := rfl

/-! ## Literal-quote variants (`csvLiteral`, `tsv`) -/

example : rows .csvLiteral "\"a,b\"" = .ok [[bs "\"a", bs "b\""]] := rfl
example : rows .csvLiteral "\"\"\"\"" = .ok [[bs "\"\"\"\""]] := rfl
example : rows .tsv "a\tb\"c\t" = .ok [[bs "a", bs "b\"c", []]] := rfl
-- Without quoting, LF always ends a record, even after a quote.
example : rows .tsv "\"a\nb\"" = .ok [[bs "\"a"], [bs "b\""]] := rfl
-- No escapes: a backslash is data, and a comma is data in TSV.
example : rows .tsv "a\\tb,c" = .ok [[bs "a\\tb,c"]] := rfl

/-! ## Raw bytes and UTF-8 -/

-- Multi-byte UTF-8 passes through unchanged; a BOM is data in the first field.
example : rows .csv "\uFEFFé,ü\n" = .ok [[bs "\uFEFFé", bs "ü"]] := rfl
-- Invalid UTF-8 is not rejected: fields are raw bytes.
example : parseRows .tsv [0xFF, 0x09, 0xC3] = .ok [[[0xFF], [0xC3]]] := rfl
-- Spaces are kept, and a quote after a space is not at the field start.
example : rows .csv " a , \"b\"" = .ok [[bs " a ", bs " \"b\""]] := rfl

/-! ## Bounds -/

example : parse { Config.csv with maxFieldBytes := 2 } (bs "ab,abc") =
    .error ⟨.fieldTooLong, 5, 0⟩ := rfl
-- The bound counts undoubled bytes: `""""` holds one byte.
example : rows { Config.csv with maxFieldBytes := 1 } "\"\"\"\"" = .ok [[bs "\""]] := rfl
example : parse { Config.csv with maxFields := 2 } (bs "a,b\na,b,c") =
    .error ⟨.tooManyFields, 7, 1⟩ := rfl
example : parse { Config.tsv with maxFields := 0 } (bs "a\n") = .error ⟨.tooManyFields, 1, 0⟩ := rfl

/-! ## Incremental reading -/

-- Chunks split inside a quoted field, between a quote pair, and between CR and LF.
private def chunked (cfg : Config) (chunks : List (List UInt8)) : Except Error (List Record) := do
  let (s, rs) ← chunks.foldlM (fun (s, acc) c => do
    let (s, rs) ← feed cfg s c
    pure (s, acc ++ rs)) (State.init, [])
  let last ← finish cfg s
  pure (rs ++ last.toList)

private def sample : String := "\"a\nb\"\"\",c\r\nd"

example : chunked .csv [bs "\"a", bs "\nb\"", bs "\"\",c\r", bs "\nd"] = parse .csv (bs sample) :=
  rfl
example : parse .csv (bs sample) =
    .ok [⟨0, 0, [bs "a\nb\"", bs "c"], .crlf⟩, ⟨1, 11, [bs "d"], .eof⟩] := rfl
-- One record is emitted by the byte that completes it, not before.
example : (feed .csv .init (bs "a,b\r")).map (·.2) = .ok [] := rfl
example : (feed .csv .init (bs "a,b\r\n")).map (·.2) = .ok [⟨0, 0, [bs "a", bs "b"], .crlf⟩] := rfl

-- The `KLBytes` adapter feeds each leaf as a chunk; here CR and LF sit in different leaves.
private def leaf (bytes : List UInt8) : KLBytes :=
  KLBytes.ofBytes (.leaf bytes.length (KBytes.leVal bytes)) rfl

example : parseKLBytes .tsvQuoted (leaf (bs "\"x\ty\"\r") ++ leaf (bs "\nz")) =
    .ok [⟨0, 0, [bs "x\ty"], .crlf⟩, ⟨1, 7, [bs "z"], .eof⟩] := rfl
example : parseKLBytes .csvLiteral KLBytes.empty = .ok [] := rfl

end Silmaril.Formats.Delimited.Tests
