module

import Silmaril.Computability.BusyBeaver.Cryptids.ZF192.Thms
meta import Silmaril.Computability.BusyBeaver.Cryptids.ZF192.Defs
meta import Silmaril.Computability.BusyBeaver.Cryptids.ZF192.BinaryTape
meta import Silmaril.Computability.BusyBeaver.Cryptids.Published.Defs
meta import Silmaril.Computability.BusyBeaver.NamedTable.Defs

open Silmaril.Computability.BusyBeaver.Cryptids
open Silmaril.Computability.BusyBeaver.Cryptids.ZF192

-- Also exercise the catalogue's executable parser on the same bytes.
#guard decide (zf192.map (·.rows) = some table.rows)

#print axioms render_table
#print axioms transition_matches
#print axioms step_matches
#print axioms terminal_right
#print axioms terminal_left
#print axioms run_matches
#print axioms encode_physicalStart
#print axioms working_run
#print axioms firstHalt_iff_terminal
#print axioms firstHalt_iff_source_terminal
#print axioms firstHalt_iff_physical_observation
#print axioms halts_iff_exists_firstHalt
