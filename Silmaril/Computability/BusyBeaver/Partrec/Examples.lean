module

import Silmaril.Computability.BusyBeaver.Partrec.Thms
meta import Silmaril.Computability.BusyBeaver.Partrec.Defs
meta import Silmaril.Computability.BusyBeaver.Uniform.TM0.Defs
meta import Silmaril.Computability.BusyBeaver.Uniform.Defs

namespace Silmaril.Computability.BusyBeaver

private def writeOnBlank : Turing.TM0.Machine Bool Bool
  | false, false => some (true, .write true)
  | _, _ => none

private def body := TableCode.TM0Body.ofLists writeOnBlank [false, true] [true]

private def stopsAt (p : TableCode) (n : Nat) : Bool :=
  let c := TableCode.init 0 []
  (p.runFrom c (n - 1)).isSome && (p.runFrom c n).isNone

#guard (body.withInput []).1 + 1 = 7
#guard (body.withInput []).2.1 + 1 = 2
#guard stopsAt (body.withInput []) 5
#guard stopsAt (body.withInput [true]) 3

#guard Turing.ToPartrec.Code.succ == PartrecCompiler.lower .succ

end Silmaril.Computability.BusyBeaver
