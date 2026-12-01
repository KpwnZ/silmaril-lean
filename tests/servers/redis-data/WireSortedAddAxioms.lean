module

import Silmaril.Servers.Redis.Data.SortedSets.Thms
import Silmaril.Servers.Redis.SortedSetArgv.IntegerScore.Thms
import Silmaril.Servers.Redis.SortedSetArgv.Add.Thms
import Silmaril.Servers.Redis.WireHistory.SortedAdd.Thms
import Silmaril.Servers.Redis.WireExec.SortedAdd.Thms
import all Silmaril.Servers.Redis.WireExec.SortedAdd.Checks

open Silmaril.Servers.Redis

#print axioms Data.SortedSets.atomic_iff

#print axioms SortedSetArgv.IntegerScore.significand_exact
#print axioms SortedSetArgv.IntegerScore.integerBits_unpacks
#print axioms SortedSetArgv.IntegerScore.integerScore_admitted
#print axioms SortedSetArgv.IntegerScore.score_iff
#print axioms SortedSetArgv.IntegerScore.bits_iff

#print axioms SortedSetArgv.Add.scan_iff
#print axioms SortedSetArgv.Add.readPairs_iff
#print axioms SortedSetArgv.Add.decode_iff

#print axioms WireHistory.SortedAdd.decode_inherited
#print axioms WireHistory.SortedAdd.decode_selected
#print axioms WireHistory.SortedAdd.inherited_unselected
#print axioms WireHistory.SortedAdd.decode_iff
#print axioms WireHistory.SortedAdd.decodeFrame_iff
#print axioms WireHistory.SortedAdd.decodeLog_iff
#print axioms WireHistory.SortedAdd.response_injective
#print axioms WireHistory.SortedAdd.zadd_step_iff
#print axioms WireHistory.SortedAdd.wireReplay_iff
#print axioms WireHistory.SortedAdd.replay_occurrences
#print axioms WireHistory.SortedAdd.wireOutcomes_iff

#print axioms WireExec.SortedAdd.decodeClient_iff
#print axioms WireExec.SortedAdd.complete_iff
#print axioms WireExec.SortedAdd.wireReplay_iff
#print axioms WireExec.SortedAdd.wireOutcomes_iff
#print axioms WireExec.SortedAdd.replay_exec
#print axioms WireExec.SortedAdd.queued_slots
#print axioms WireExec.SortedAdd.mixedUnbatchedReplay
#print axioms WireExec.SortedAdd.mixedExecReplay
#print axioms WireExec.SortedAdd.mixedExecOccurrences
#print axioms WireExec.SortedAdd.frameBoundaries
#print axioms WireExec.SortedAdd.rejectedQueue
