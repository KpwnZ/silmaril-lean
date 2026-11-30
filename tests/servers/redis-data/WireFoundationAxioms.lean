module

import Silmaril.Servers.Redis.FoundationArgv.Thms
import Silmaril.Servers.Redis.ListArgv.Thms
import Silmaril.Servers.Redis.StringArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.Foundation.Thms
import all Silmaril.Servers.Redis.WireExec.Foundation.Checks
import Silmaril.Servers.Redis.WireExec.Foundation.Thms
import Silmaril.Servers.Redis.WireExec.Thms

open Silmaril.Servers.Redis

#print axioms FoundationArgv.decode_iff
#print axioms ListArgv.decimal_iff
#print axioms StringArgv.pairs_iff
#print axioms WireHistory.routeWith_iff
#print axioms WireHistory.wireOutcomesWith_iff
#print axioms WireHistory.Foundation.decode_inherited
#print axioms WireHistory.Foundation.decode_set_options
#print axioms WireHistory.Foundation.inherited_unselected
#print axioms WireHistory.Foundation.decode_iff
#print axioms WireHistory.Foundation.decodeFrame_iff
#print axioms WireHistory.Foundation.decodeLog_iff
#print axioms WireHistory.Foundation.observedStep_eq
#print axioms WireHistory.Foundation.foundation_step_iff
#print axioms WireHistory.Foundation.wireReplay_iff
#print axioms WireHistory.Foundation.wireOutcomes_iff
#print axioms WireExec.Foundation.decodeClient_iff
#print axioms WireExec.Foundation.wireReplay_iff
#print axioms WireExec.Foundation.wireOutcomes_iff
#print axioms WireExec.replay_execWith
#print axioms WireExec.Foundation.execReplay
#print axioms WireExec.Foundation.unbatchedReplay
#print axioms WireExec.Foundation.fifoOccurrences
#print axioms WireExec.Foundation.rejectionBoundaries
