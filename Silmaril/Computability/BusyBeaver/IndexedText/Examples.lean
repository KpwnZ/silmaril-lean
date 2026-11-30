module

import Silmaril.Computability.BusyBeaver.IndexedText.Thms
meta import Silmaril.Computability.BusyBeaver.IndexedText.Defs
meta import Silmaril.Computability.BusyBeaver.Notation

namespace Silmaril.Computability.BusyBeaver.IndexedText

-- From blank, visit state 283, then return to read symbol 10 at cell zero.
private def highIndices : String :=
  let row (first : String) := " ".intercalate (first :: List.replicate 10 "---") ++ "\n"
  String.join (row "10:R:283" :: List.replicate 282 (row "---") ++ [row "0:L:0"])

#guard (parse highIndices).map (fun p => (p.maxState, p.maxSymbol)) = some (283, 10)
#guard (parse highIndices).map (fun p =>
    (p.machine.runFrom 1 Machine.initial).map (fun c => (c.state.val, c.head))) = some (some (283, 1))
#guard (parse highIndices).map (fun p =>
    (p.machine.runFrom 2 Machine.initial).map (fun c => (c.state.val, c.head, c.tape.head.val))) =
  some (some (0, 0, 10))
#guard (parse highIndices).map (fun p => p.machine.haltWithin 3) = some (some 3)
#guard (parse highIndices).map print = some highIndices

private def champion := "1:R:1 1:L:1\n1:L:0 ---\n"
#guard fromLegacy "1RB1LB_1LA1RZ" = .ok champion
#guard fromLegacy "1RB1LB_1LA---" = .ok champion
#guard (parse champion).map (fun p => p.machine.haltWithin 6) = some (some 6)
#guard fromLegacy "1RZ" = .error (.invalidWrite 0 0 1)

#guard (["", "---", "\n", "---\n\n", "---\r\n", "--- \n", "---  ---\n", "---\t---\n",
    "---\n--- ---\n", "1:R:0\n", "0:R:1\n", "00:R:0\n", "0:R:00\n", "0:r:0\n",
    "0:R:0:0\n", "+0:L:0\n", "-0:L:0\n", "٠:L:0\n", "1_0:R:0\n"]).all fun s =>
  (parse s).isNone

end Silmaril.Computability.BusyBeaver.IndexedText
