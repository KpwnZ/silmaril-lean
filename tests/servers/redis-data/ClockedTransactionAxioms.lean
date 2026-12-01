module

import Silmaril.Servers.Redis.ClockedTransaction.Thms
import Silmaril.Servers.Redis.ClockedTransaction.Wire.Thms
import Silmaril.Servers.Redis.ClockedTransaction.Overlap.Thms

open Silmaril.Servers.Redis.ClockedTransaction

#print axioms runBatch_iff
#print axioms runStep_iff
#print axioms run_iff
#print axioms execute_now
#print axioms execute_other_connection
#print axioms batch_origins
#print axioms batch_now
#print axioms batch_peer
#print axioms dispatch_exec
#print axioms dispatch_closes
#print axioms dispatch_no_batch
#print axioms dispatch_queue
#print axioms dispatch_cold_close
#print axioms dispatch_dirty_command
#print axioms dispatch_dirty_exec
#print axioms dispatch_bad_exec
#print axioms dispatch_peer
#print axioms replay_queue
#print axioms replay_queue_owner
#print axioms exec_from_prefix
#print axioms execute_data
#print axioms execute_select_ok
#print axioms execute_select_outOfRange
#print axioms execute_other_database
#print axioms Wire.decode_iff
#print axioms Wire.decodeClient_iff
#print axioms Wire.decodeHistory_iff
#print axioms Wire.tape_iff
#print axioms Wire.runWire_iff
#print axioms Wire.wireReplay_complete
#print axioms Wire.wireReplay_order
#print axioms Overlap.replay_b3
#print axioms Overlap.framed_b3
#print axioms Overlap.wireReplay_b3
#print axioms Overlap.dispatch_legacy
#print axioms Overlap.run_legacy
