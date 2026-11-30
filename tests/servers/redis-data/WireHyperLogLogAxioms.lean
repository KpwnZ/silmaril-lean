module

import Silmaril.Servers.Redis.Data.HyperLogLog.Thms
import Silmaril.Servers.Redis.HllArgv.Thms
import Silmaril.Servers.Redis.WireHistory.HyperLogLog.Thms
import Silmaril.Servers.Redis.WireExec.HyperLogLog.Thms
import all Silmaril.Servers.Redis.WireExec.HyperLogLog.Checks

open Silmaril.Servers.Redis

#print axioms Data.HyperLogLog.pfadd_lookup_error
#print axioms Data.HyperLogLog.pfadd_invalid_header
#print axioms Data.HyperLogLog.pfadd_key_only
#print axioms Data.HyperLogLog.pfadd_corrupt_sparse

#print axioms HllArgv.decode_iff
#print axioms HllArgv.wrongArity_iff

#print axioms WireHistory.HyperLogLog.decode_inherited
#print axioms WireHistory.HyperLogLog.decode_selected
#print axioms WireHistory.HyperLogLog.decode_keyless
#print axioms WireHistory.HyperLogLog.inherited_unselected
#print axioms WireHistory.HyperLogLog.decode_iff
#print axioms WireHistory.HyperLogLog.decodeFrame_iff
#print axioms WireHistory.HyperLogLog.decodeLog_iff
#print axioms WireHistory.HyperLogLog.observedStep_eq
#print axioms WireHistory.HyperLogLog.inherited_step_iff
#print axioms WireHistory.HyperLogLog.pfadd_response_iff
#print axioms WireHistory.HyperLogLog.pfaddError_injective
#print axioms WireHistory.HyperLogLog.pfadd_step_iff
#print axioms WireHistory.HyperLogLog.pfadd_no_step
#print axioms WireHistory.HyperLogLog.frame_step_iff
#print axioms WireHistory.HyperLogLog.wireReplay_iff
#print axioms WireHistory.HyperLogLog.replay_occurrences
#print axioms WireHistory.HyperLogLog.wireOutcomes_iff

#print axioms WireExec.HyperLogLog.decodeClient_iff
#print axioms WireExec.HyperLogLog.complete_iff
#print axioms WireExec.HyperLogLog.wireReplay_iff
#print axioms WireExec.HyperLogLog.wireOutcomes_iff
#print axioms WireExec.HyperLogLog.replay_exec
#print axioms WireExec.HyperLogLog.pfadd_slot_iff

#print axioms WireExec.HyperLogLog.mixedUnbatchedReplay
#print axioms WireExec.HyperLogLog.mixedExecReplay
#print axioms WireExec.HyperLogLog.mixedExecOccurrences
#print axioms WireExec.HyperLogLog.corruptExecHasNoStep
