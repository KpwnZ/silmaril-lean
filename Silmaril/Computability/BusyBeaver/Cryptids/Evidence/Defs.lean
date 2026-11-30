module

public import Silmaril.Computability.BusyBeaver.Cryptids.Defs
public import Silmaril.Computability.BusyBeaver.Cryptids.Published.Defs
public import Silmaril.Computability.Halting.Defs

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.Cryptids

/-- The exact ZF192 table in the blank-start attempted-halt evidence catalogue. -/
def zf192HaltingPoint :
    Option (Silmaril.Logic.Halting.Catalogue.Point Silmaril.Computability.Halting.formats) :=
  zf192.map fun table =>
    Silmaril.Computability.Halting.busyBeaverPoint ⟨191, 1, table.toMachine⟩

/-- The exact Collatz17 table in the state-exit evidence catalogue. -/
def collatz17BeepingPoint : Option BeepingCatalogue.Point :=
  collatzBeeper.map fun ⟨_, m⟩ => BeepingCatalogue.blank m

end Silmaril.Computability.BusyBeaver.Cryptids
