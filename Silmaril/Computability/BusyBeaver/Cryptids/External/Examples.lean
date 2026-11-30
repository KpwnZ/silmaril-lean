module

import Silmaril.Computability.BusyBeaver.Cryptids.External.Thms
meta import Silmaril.Computability.BusyBeaver.Cryptids.External.Defs
meta import Silmaril.Computability.BusyBeaver.Uniform.Defs

namespace Silmaril.Computability.BusyBeaver.Cryptids.External

private def markedSource : String :=
  "#! format beeper-events-v1\n#! states 2\n#! start 0\n#! blank 0\n#! head 0\n" ++
  "0 0 1 R 1 1\n0 1 0 L 1 0\n1 0 0 L 0 0\n1 1 1 R 0 0\n"

private def companionSource : String :=
  "#! format beeper-v1\n#! states 3\n#! start 0\n#! beep 1\n#! blank 0\n#! head 0\n" ++
  "0 0 1 R 1\n0 1 0 L 2\n1 0 0 L 0\n1 1 1 R 0\n2 0 0 L 0\n2 1 1 R 0\n"

private def marked := Beeper.parse (maxState := 1) (.transition 0 0) markedSource
private def companion := Beeper.parse (maxState := 2) (.exit 1) companionSource

#guard marked.bind Beeper.render == some markedSource
#guard companion.bind Beeper.render == some companionSource
#guard marked.map (·.tableCode.entry 0 0) == some (some (1, true, 1))

#guard (marked.map (fun m => (List.range 3).map m.beepAt)) == some [false, true, false]
#guard (companion.map (fun m => (List.range 3).map m.beepAt)) == some [false, false, true]
#guard (do
  let m ← marked
  let c ← companion
  return checkQuotient m c (fun q => if q == 0 then 0 else 1)) == some true
#guard (do
  let m ← marked
  let c ← companion
  return checkQuotient m c (fun _ => 0)) == some false

#guard (Beeper.parse (maxState := 1) (.transition 1 0) markedSource).isNone
#guard (Beeper.parse (maxState := 1) (.transition 0 0)
  (markedSource.replace "0 1 0 L 1 0" "0 0 0 L 1 0")).isNone
#guard (Beeper.parse (maxState := 1) (.transition 0 0)
  (markedSource.replace "0 0 1 R 1 1" "0 0 1 R 2 1")).isNone
#guard (Beeper.parse (maxState := 1) (.transition 0 0)
  (markedSource.replace "#! blank 0" "#! blank 1")).isNone

#print axioms beep_shift
#print axioms Beeper.tableCode_decode

end Silmaril.Computability.BusyBeaver.Cryptids.External
