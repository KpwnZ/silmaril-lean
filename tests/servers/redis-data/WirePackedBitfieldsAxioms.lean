module

import Silmaril.Servers.Redis.PackedBitfieldArgv.Thms
import Silmaril.Servers.Redis.WireHistory.PackedBitfields.Thms
import Silmaril.Servers.Redis.WireExec.PackedBitfields.Thms

open Silmaril.Servers.Redis

#print axioms PackedBitfieldArgv.name_iff
#print axioms PackedBitfieldArgv.readOps_iff
#print axioms PackedBitfieldArgv.decode_iff

#print axioms WireHistory.PackedBitfields.decode_inherited
#print axioms WireHistory.PackedBitfields.decode_selected
#print axioms WireHistory.PackedBitfields.inherited_unselected
#print axioms WireHistory.PackedBitfields.decode_iff
#print axioms WireHistory.PackedBitfields.decodeFrame_iff
#print axioms WireHistory.PackedBitfields.decodeLog_iff
#print axioms WireHistory.PackedBitfields.observedStep_eq
#print axioms WireHistory.PackedBitfields.inherited_step_iff
#print axioms WireHistory.PackedBitfields.packedError_injective
#print axioms WireHistory.PackedBitfields.packed_step_iff
#print axioms WireHistory.PackedBitfields.packed_response_iff
#print axioms WireHistory.PackedBitfields.frame_step_iff
#print axioms WireHistory.PackedBitfields.wireReplay_iff
#print axioms WireHistory.PackedBitfields.replay_occurrences
#print axioms WireHistory.PackedBitfields.wireOutcomes_iff

#print axioms WireExec.PackedBitfields.decodeClient_iff
#print axioms WireExec.PackedBitfields.complete_iff
#print axioms WireExec.PackedBitfields.wireReplay_iff
#print axioms WireExec.PackedBitfields.wireOutcomes_iff
#print axioms WireExec.PackedBitfields.replay_exec
