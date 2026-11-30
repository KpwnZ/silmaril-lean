module

import Silmaril.Servers.Redis.SortedSetArgv.Thms
import Silmaril.Servers.Redis.WireHistory.SortedSets.Thms
import Silmaril.Servers.Redis.WireExec.SortedSets.Thms
import all Silmaril.Servers.Redis.WireExec.SortedSets.Checks

open Silmaril.Servers.Redis

#print axioms SortedSetArgv.name_iff
#print axioms SortedSetArgv.decode_iff

#print axioms WireHistory.SortedSets.decode_inherited
#print axioms WireHistory.SortedSets.decode_selected
#print axioms WireHistory.SortedSets.inherited_unselected
#print axioms WireHistory.SortedSets.decode_iff
#print axioms WireHistory.SortedSets.decodeFrame_iff
#print axioms WireHistory.SortedSets.decodeLog_iff
#print axioms WireHistory.SortedSets.observedStep_eq
#print axioms WireHistory.SortedSets.inherited_step_iff
#print axioms WireHistory.SortedSets.sortedSet_step_iff
#print axioms WireHistory.SortedSets.wireReplay_iff
#print axioms WireHistory.SortedSets.wireOutcomes_iff

#print axioms WireExec.SortedSets.decodeClient_iff
#print axioms WireExec.SortedSets.complete_iff
#print axioms WireExec.SortedSets.wireReplay_iff
#print axioms WireExec.SortedSets.wireOutcomes_iff
#print axioms WireExec.SortedSets.replay_exec

#print axioms WireExec.SortedSets.sampleCorrelation
#print axioms WireExec.SortedSets.execBothOrders
#print axioms WireExec.SortedSets.unbatchedReplay
#print axioms WireExec.SortedSets.queuedSlots
#print axioms WireExec.SortedSets.repeatedOccurrences
#print axioms WireExec.SortedSets.fifoOccurrences
#print axioms WireExec.SortedSets.rejectionBoundaries
#print axioms WireExec.SortedSets.framingAndExecRejection
#print axioms WireExec.SortedSets.excludedRoutes
