module

import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Servers.Redis.WireExec.Strings.Thms
import all Silmaril.Servers.Redis.WireExec.Strings.Checks

open Silmaril.Servers.Redis.WireExec

#print axioms control_read_iff
#print axioms occurrences_exact
#print axioms Strings.decodePrefix_iff
#print axioms Strings.decodeClient_iff
#print axioms Strings.prefix_slots
#print axioms Strings.complete_iff
#print axioms Strings.wireReplay_iff
#print axioms Strings.wireOutcomes_iff
#print axioms Strings.replay_exec
#print axioms Strings.twoClient
#print axioms Strings.noPartial
