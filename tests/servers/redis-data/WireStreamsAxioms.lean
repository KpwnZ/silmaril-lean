module

import Silmaril.Servers.Redis.StreamArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Streams.Thms
import Silmaril.Servers.Redis.WireExec.Streams.Thms
import all Silmaril.Servers.Redis.WireExec.Streams.Checks

open Silmaril.Servers.Redis

#print axioms StreamArgv.name_iff
#print axioms StreamArgv.component_iff
#print axioms StreamArgv.id_iff
#print axioms StreamArgv.decode_iff

#print axioms WireHistory.Streams.decode_inherited
#print axioms WireHistory.Streams.decode_selected
#print axioms WireHistory.Streams.inherited_unselected
#print axioms WireHistory.Streams.decode_iff
#print axioms WireHistory.Streams.decodeFrame_iff
#print axioms WireHistory.Streams.decodeLog_iff
#print axioms WireHistory.Streams.observedStep_eq
#print axioms WireHistory.Streams.inherited_step_iff
#print axioms WireHistory.Streams.stream_step_iff
#print axioms WireHistory.Streams.wireReplay_iff
#print axioms WireHistory.Streams.wireOutcomes_iff

#print axioms WireExec.Streams.decodeClient_iff
#print axioms WireExec.Streams.complete_iff
#print axioms WireExec.Streams.wireReplay_iff
#print axioms WireExec.Streams.wireOutcomes_iff
#print axioms WireExec.Streams.replay_exec

#print axioms WireExec.Streams.sampleCorrelation
#print axioms WireExec.Streams.execBothOrders
#print axioms WireExec.Streams.unbatchedReplay
#print axioms WireExec.Streams.queuedSlots
#print axioms WireExec.Streams.repeatedOccurrences
#print axioms WireExec.Streams.fifoOccurrences
#print axioms WireExec.Streams.rejectionBoundaries
#print axioms WireExec.Streams.framingAndExecRejection
#print axioms WireExec.Streams.excludedRoutes
