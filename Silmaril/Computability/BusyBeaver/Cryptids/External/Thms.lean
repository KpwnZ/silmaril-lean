module

public import Silmaril.Computability.BusyBeaver.Cryptids.External.Defs
public import Silmaril.Computability.BusyBeaver.Uniform.Thms
import Silmaril.Proofs.Computability.BusyBeaver.Cryptids.External

public section

namespace Silmaril.Computability.BusyBeaver.Cryptids.External

/-- The arbitrary-size code gives exactly the imported ordinary program. -/
@[simp] theorem Beeper.tableCode_decode {maxState : Nat} (beeper : Beeper maxState) :
    beeper.tableCode.decode = beeper.program :=
  TableCode.decode_encode beeper.program

/-- A successful quotient check relates the entire marked trace to the companion exit trace.
A marked attempt corresponds to the same companion entry, and the exit is one attempt later. -/
theorem beep_shift {markedMax companionMax : Nat}
    (marked : Beeper markedMax) (companion : Beeper companionMax)
    (stateMap : Fin (companionMax + 1) → Fin (markedMax + 1))
    (checked : checkQuotient marked companion stateMap = true) (n : Nat) :
    marked.beepAt (n + 1) = companion.beepAt (n + 2) :=
  Proofs.beep_shift marked companion stateMap checked n

end Silmaril.Computability.BusyBeaver.Cryptids.External
