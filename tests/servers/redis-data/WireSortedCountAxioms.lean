module

import Silmaril.Servers.Redis.SortedSetArgv.Count.Thms
import Silmaril.Servers.Redis.WireHistory.SortedCount.Thms
import Silmaril.Servers.Redis.WireExec.SortedCount.Thms
import all Silmaril.Servers.Redis.WireExec.SortedCount.Checks

open Silmaril.Servers.Redis

#print axioms Data.SortedSets.zcount_store
#print axioms Data.SortedSets.zcount_atomic_iff
#print axioms Data.SortedSets.zcount_missing
#print axioms Data.SortedSets.zcount_wrongType

#print axioms SortedSetArgv.Count.significand_exact
#print axioms SortedSetArgv.Count.integerBits_unpacks
#print axioms SortedSetArgv.Count.integerScore_admitted
#print axioms SortedSetArgv.Count.score_iff
#print axioms SortedSetArgv.Count.bound_iff
#print axioms SortedSetArgv.Count.decode_iff

#print axioms WireHistory.SortedCount.decode_inherited
#print axioms WireHistory.SortedCount.decode_selected
#print axioms WireHistory.SortedCount.inherited_unselected
#print axioms WireHistory.SortedCount.decode_iff
#print axioms WireHistory.SortedCount.decodeFrame_iff
#print axioms WireHistory.SortedCount.decodeLog_iff
#print axioms WireHistory.SortedCount.response_injective
#print axioms WireHistory.SortedCount.zcount_step_iff
#print axioms WireHistory.SortedCount.wireReplay_iff
#print axioms WireHistory.SortedCount.replay_occurrences
#print axioms WireHistory.SortedCount.wireOutcomes_iff

#print axioms WireExec.SortedCount.decodeClient_iff
#print axioms WireExec.SortedCount.complete_iff
#print axioms WireExec.SortedCount.wireReplay_iff
#print axioms WireExec.SortedCount.wireOutcomes_iff
#print axioms WireExec.SortedCount.replay_exec
#print axioms WireExec.SortedCount.queued_slots
#print axioms WireExec.SortedCount.mixedUnbatchedReplay
#print axioms WireExec.SortedCount.mixedExecReplay
#print axioms WireExec.SortedCount.mixedExecOccurrences
#print axioms WireExec.SortedCount.frameBoundaries
#print axioms WireExec.SortedCount.rejectedQueue
