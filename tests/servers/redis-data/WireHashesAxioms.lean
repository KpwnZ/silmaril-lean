module

import Silmaril.Servers.Redis.HashArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.Arrays.Thms
import Silmaril.Servers.Redis.WireExec.Arrays.Thms

open Silmaril.Servers.Redis

#print axioms HashArgv.lookup_name_iff
#print axioms HashArgv.readCount_iff
#print axioms HashArgv.decode_iff
#print axioms HashArgv.driveFrame_executed_iff
#print axioms HashArgv.driveFrame_rejected_iff
#print axioms WireHistory.decode_hash
#print axioms WireHistory.observedStep_eq

#print axioms WireHistory.Arrays.decode_iff
#print axioms WireHistory.Arrays.decodeFrame_iff
#print axioms WireHistory.Arrays.decodeLog_iff
#print axioms WireHistory.Arrays.observedStep_eq
#print axioms WireHistory.Arrays.hash_step_iff
#print axioms WireHistory.Arrays.counted_hash_step_iff
#print axioms WireHistory.Arrays.wireReplay_iff
#print axioms WireHistory.Arrays.wireOutcomes_iff
#print axioms WireHistory.Arrays.replay_occurrences

#print axioms WireExec.Arrays.decodeClient_iff
#print axioms WireExec.Arrays.complete_iff
#print axioms WireExec.Arrays.wireReplay_iff
#print axioms WireExec.Arrays.wireOutcomes_iff
#print axioms WireExec.Arrays.replay_exec
