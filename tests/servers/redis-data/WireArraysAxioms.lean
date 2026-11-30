module

import Silmaril.Servers.Redis.ArrayArgv.Thms
import Silmaril.Servers.Redis.Data.ResponseAdapter.Thms
import Silmaril.Servers.Redis.WireHistory.Arrays.Thms
import Silmaril.Servers.Redis.WireExec.Arrays.Thms

open Silmaril.Servers.Redis

#print axioms Data.ResponseAdapter.mapError_injective
#print axioms Data.ResponseAdapter.atomic_iff
#print axioms ArrayArgv.name_iff
#print axioms ArrayArgv.index_iff
#print axioms ArrayArgv.decode_iff

#print axioms WireHistory.Arrays.decode_inherited
#print axioms WireHistory.Arrays.decode_selected
#print axioms WireHistory.Arrays.inherited_unselected
#print axioms WireHistory.Arrays.decode_iff
#print axioms WireHistory.Arrays.decodeFrame_iff
#print axioms WireHistory.Arrays.decodeLog_iff
#print axioms WireHistory.Arrays.observedStep_eq
#print axioms WireHistory.Arrays.inherited_step_iff
#print axioms WireHistory.Arrays.arrayError_injective
#print axioms WireHistory.Arrays.array_step_iff
#print axioms WireHistory.Arrays.wireReplay_iff
#print axioms WireHistory.Arrays.wireOutcomes_iff
#print axioms WireHistory.Arrays.replay_occurrences

#print axioms WireExec.Arrays.decodeClient_iff
#print axioms WireExec.Arrays.complete_iff
#print axioms WireExec.Arrays.wireReplay_iff
#print axioms WireExec.Arrays.wireOutcomes_iff
#print axioms WireExec.Arrays.replay_exec

-- The cap counts positions inclusively and independently of direction.
example : Data.Arrays.checkRangeLength 999999 0 = .ok 1000000 ∧
    Data.Arrays.checkRangeLength 0 1000000 = .error .rangeTooLarge := ⟨rfl, rfl⟩

-- Above the signed reply boundary, the logical reply remains an exact integer.
example :
    let key := ListArgv.ascii "a"
    let store := Data.Store.empty.write key (some (.array ⟨[(2 ^ 64 - 2, [])]⟩))
    Data.Arrays.step store (.arlen key) = (.ok (.integer (2 ^ 64 - 1)), store) := rfl
