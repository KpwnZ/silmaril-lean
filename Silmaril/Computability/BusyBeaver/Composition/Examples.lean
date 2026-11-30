module

import Silmaril.Computability.BusyBeaver.Composition.Notation.Thms
meta import Silmaril.Computability.BusyBeaver.Composition.Compiler.Defs
meta import Silmaril.Computability.BusyBeaver.Composition.Notation.Defs
meta import Silmaril.Computability.BusyBeaver.Notation

namespace Silmaril.Computability.BusyBeaver

private def compiledHaltWithin (g : Gate) (left right : String) (fuel : Nat) :
    Except NotationError (Option Nat) :=
  (Program.composeParsed g left right).map fun p => p.machine.haltWithin fuel

-- Dovetailing reaches either immediate halt even while the other machine moves forever.
#guard (compiledHaltWithin .either "0RA" "---" 64).toOption.any Option.isSome
#guard (compiledHaltWithin .either "---" "0RA" 64).toOption.any Option.isSome
#guard compiledHaltWithin .both "0RA" "---" 64 = .ok none

-- The compiled AND continues after the first halt.
#guard (compiledHaltWithin .both "---" "0RB_---" 80).toOption.any Option.isSome

-- A BB(2) champion, a two-step halt, and a cycler from wiki revision 5358.
private def champion := "1RB1LB_1LA1RZ"
private def twoStepHalt := "1RB---_1RZ---"
private def cycler := "1RB1RB_0LA---"

#guard ((Program.parse champion).map fun p => p.machine.haltWithin 6) = .ok (some 6)
#guard ((Program.parse twoStepHalt).map fun p => p.machine.haltWithin 2) = .ok (some 2)
#guard compiledHaltWithin .either champion "1RZ" 0 = .error (.invalidWrite 0 0 1)

-- Even the smallest operands use an expanded alphabet on the generated tape.
#guard ((Program.parse "---").map fun p => (p.haltAnd p).maxSymbol + 1) = .ok 33

private def roundHaltedWithin (g : Gate) (left right : String) (fuel : Nat) :
    Except NotationError Bool := do
  let p ← Program.parse left
  let q ← Program.parse right
  return !(Composition.run g p.machine q.machine fuel).any (fun c => c.l.isSome)

-- The second source writes at zero, moves left, and returns to read its write.
-- Three source attempts and one explicit TM2 halt consume four transitions.
#guard roundHaltedWithin .both "---" "1LB---_0RA---" 3 = .ok false
#guard roundHaltedWithin .both "---" "1LB---_0RA---" 4 = .ok true

#guard roundHaltedWithin .both champion twoStepHalt 7 = .ok true
#guard roundHaltedWithin .either cycler champion 7 = .ok true
#guard roundHaltedWithin .either champion cycler 7 = .ok true
#guard roundHaltedWithin .both champion cycler 7 = .ok false

end Silmaril.Computability.BusyBeaver
