module

import Silmaril.Servers.Redis.BitmapArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Bitmaps.Thms
import Silmaril.Servers.Redis.WireExec.Bitmaps.Thms
import all Silmaril.Servers.Redis.WireExec.Bitmaps.Checks

open Silmaril.Servers.Redis

#print axioms BitmapArgv.name_iff
#print axioms BitmapArgv.readInteger_iff
#print axioms BitmapArgv.readUnit_iff
#print axioms BitmapArgv.decode_iff
#print axioms WireHistory.Bitmaps.decode_inherited
#print axioms WireHistory.Bitmaps.decode_selected
#print axioms WireHistory.Bitmaps.inherited_unselected
#print axioms WireHistory.Bitmaps.decode_iff
#print axioms WireHistory.Bitmaps.decodeFrame_iff
#print axioms WireHistory.Bitmaps.decodeLog_iff
#print axioms WireHistory.Bitmaps.observedStep_eq
#print axioms WireHistory.Bitmaps.inherited_step_iff
#print axioms WireHistory.Bitmaps.bitmap_step_iff
#print axioms WireHistory.Bitmaps.wireReplay_iff
#print axioms WireHistory.Bitmaps.wireOutcomes_iff
#print axioms WireExec.Bitmaps.decodeClient_iff
#print axioms WireExec.Bitmaps.complete_iff
#print axioms WireExec.Bitmaps.wireReplay_iff
#print axioms WireExec.Bitmaps.wireOutcomes_iff
#print axioms WireExec.Bitmaps.replay_exec
#print axioms WireExec.Bitmaps.observer_before_or_after
#print axioms WireExec.Bitmaps.execBothOrders
#print axioms WireExec.Bitmaps.fixtureObserver
#print axioms WireExec.Bitmaps.unbatchedReplay
#print axioms WireExec.Bitmaps.fifoOccurrences
#print axioms WireExec.Bitmaps.rejectionBoundaries
#print axioms WireExec.Bitmaps.framingAndExecRejection
#print axioms WireExec.Bitmaps.excludedRoutes
