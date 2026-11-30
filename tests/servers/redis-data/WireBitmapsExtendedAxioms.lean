module

import Silmaril.Servers.Redis.BitmapArgv.Extended.Thms
import Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended.Thms
import Silmaril.Servers.Redis.WireExec.Bitmaps.Extended.Thms
import Silmaril.Servers.Redis.WireExec.Bitmaps.Thms
import all Silmaril.Servers.Redis.WireExec.Bitmaps.Extended.Checks

open Silmaril.Servers.Redis

#print axioms BitmapArgv.Extended.name_iff
#print axioms BitmapArgv.Extended.operation_iff
#print axioms BitmapArgv.Extended.readInt_iff
#print axioms BitmapArgv.Extended.readPosition_iff
#print axioms BitmapArgv.Extended.decode_iff
#print axioms WireHistory.Bitmaps.Extended.decode_inherited
#print axioms WireHistory.Bitmaps.Extended.decode_selected
#print axioms WireHistory.Bitmaps.Extended.inherited_unselected
#print axioms WireHistory.Bitmaps.Extended.decode_iff
#print axioms WireHistory.Bitmaps.Extended.decodeFrame_iff
#print axioms WireHistory.Bitmaps.Extended.decodeLog_iff
#print axioms WireHistory.Bitmaps.Extended.observedStep_eq
#print axioms WireHistory.Bitmaps.Extended.bitmap_step_iff
#print axioms WireHistory.Bitmaps.Extended.wireReplay_iff
#print axioms WireHistory.Bitmaps.Extended.wireOutcomes_iff
#print axioms WireExec.Bitmaps.typed_observer_before_or_after
#print axioms WireExec.Bitmaps.Extended.decodeClient_iff
#print axioms WireExec.Bitmaps.Extended.complete_iff
#print axioms WireExec.Bitmaps.Extended.wireReplay_iff
#print axioms WireExec.Bitmaps.Extended.wireOutcomes_iff
#print axioms WireExec.Bitmaps.Extended.replay_exec
#print axioms WireExec.Bitmaps.Extended.observer_before_or_after
#print axioms WireExec.Bitmaps.Extended.execBothOrders
#print axioms WireExec.Bitmaps.Extended.fixtureObserver
#print axioms WireExec.Bitmaps.Extended.unbatchedReplay
#print axioms WireExec.Bitmaps.Extended.queuedSlots
#print axioms WireExec.Bitmaps.Extended.repeatedOccurrences
#print axioms WireExec.Bitmaps.Extended.fifoOccurrences
#print axioms WireExec.Bitmaps.Extended.rejectionBoundaries
#print axioms WireExec.Bitmaps.Extended.framingAndExecRejection
#print axioms WireExec.Bitmaps.Extended.excludedRoutes
