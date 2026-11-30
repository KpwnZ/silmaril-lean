module

public import Silmaril.Computability.BusyBeaver.IndexedText.Defs
public import Silmaril.Computability.BusyBeaver.Uniform.Defs
import Silmaril.Proofs.Computability.BusyBeaver.IndexedText.RoundTrip

public section

namespace Silmaril.Computability.BusyBeaver.IndexedText

/-- Printing and parsing preserves the entire typed transition table. -/
theorem parse_print (p : Program) : parse (print p) = some p :=
  Proofs.parse_print p

/-- Each accepted string is exactly the canonical printing of its parsed program. -/
theorem print_parse {source : String} {p : Program} (h : parse source = some p) :
    print p = source :=
  Proofs.print_parse h

/-- Translating legacy text preserves the elaborated program, including its halt convention. -/
theorem parse_fromLegacy (source : String) :
    (fromLegacy source).map parse = (Program.parse source).map some := by
  unfold fromLegacy
  cases Program.parse source <;> simp [Except.map, parse_print]

/-- Printing the decoded program, parsing the text, and encoding again normalizes a uniform code. -/
theorem encode_parse_print_decode (code : TableCode) :
    (parse (print code.decode)).map TableCode.encode = some code.normalize :=
  congrArg (Option.map TableCode.encode) (parse_print code.decode)

end Silmaril.Computability.BusyBeaver.IndexedText
