module

import Silmaril.Computability.BusyBeaver.Cryptids.Thms
import Silmaril.Computability.BusyBeaver.Cryptids.Evidence.Defs
import Silmaril.Computability.BusyBeaver.Cryptids.Other.Defs
meta import Silmaril.Computability.BusyBeaver.Cryptids.Defs
meta import Silmaril.Computability.BusyBeaver.Cryptids.Evidence.Defs
meta import Silmaril.Computability.BusyBeaver.Beeping.Catalogue.Defs
meta import Silmaril.Computability.BusyBeaver.Cryptids.Indexed.Defs
meta import Silmaril.Computability.BusyBeaver.Cryptids.Published.Defs
meta import Silmaril.Computability.BusyBeaver.Cryptids.Other.Defs
meta import Silmaril.Computability.BusyBeaver.NamedTable.Defs

namespace Silmaril.Computability.BusyBeaver.Cryptids

private def dimensionsMatch (literal : Literal) : Bool :=
  match literal.program with
  | .error _ => false
  | .ok p => (p.maxState + 1, p.maxSymbol + 1) == (literal.states, literal.symbols)

#guard ([
  bigfoot33, bigfoot7, hydra, bonusCryptid, antihydra, lucysMoonlight, edge06, edge07, edge08,
  edge09, spaceNeedle, edge11, edge12, edge13, edge14, edge15, edge16, edge17, edge18, edge19,
  edge20, edge21, chaotic01, chaotic02, chaotic03, chaotic04, chaotic05, chaotic06, strongErdos15,
  strongErdos54, strongErdos14, sloane64, ternaryVariant144, ternaryVariant215, weakCollatz14,
  weakCollatz103, fiveNPlusOne9, fiveNPlusOne83, conwayAmusical8, goldbach25, goldbach21,
  goldbach19, goldbach106, fermatPrime25, oddMultiplyPerfect233, oddPerfect24, kurepa19,
  legendre21, oppermann22, hydra9, mother1RC, weakErdos44, weakErdos54, fermatPrimes16,
  twinPrimes18, collatz17, motherTemplate, mother1LC, mother1LA, mother0LC, mother0RC, mother0LD,
  mother1RD, mother0RD
  ] : List Literal).all dimensionsMatch

#guard hydra9Variants.length == 24
#guard hydra9Variants.all dimensionsMatch
#guard hydra9Variants[1]?.map (·.source) ==
  some ((hydra9.source.dropEnd 3).toString ++ "1RZ")

private def roundTrip {states symbols : Nat} (decoded : Option (IndexedTable states symbols))
    (halt : Nat) (source : String) : Bool :=
  decoded.map (·.render halt) == some source

#guard roundTrip zf192 192 zf192Source
#guard roundTrip pa196 196 pa196Source
#guard roundTrip zfcI3334 334 zfcI3334Source
#guard roundTrip riemann95 95 riemann95Source
#guard roundTrip brocard28 28 brocard28Source
#guard roundTrip brocard27 27 brocard27Source
#guard roundTrip riesel45 45 riesel45Source
#guard roundTrip pEqualsNp278 278 pEqualsNp278Source
#guard roundTrip pEqualsPspace291 291 pEqualsPspace291Source
#guard roundTrip pEqualsPp295 295 pEqualsPp295Source
#guard roundTrip npEqualsConp317 317 npEqualsConp317Source
#guard roundTrip factorization324 324 factorization324Source
#guard roundTrip discreteLog400 400 discreteLog400Source
#guard roundTrip linearMultiply403 403 linearMultiply403Source
#guard roundTrip graphIsomorphism415 415 graphIsomorphism415Source
#guard roundTrip linearNtt469 469 linearNtt469Source
#guard roundTrip twinPrimes19 19 twinPrimes19Source
#guard roundTrip npInPPoly325 325 npInPPoly325Source
#guard roundTrip promiseBpp333 333 promiseBpp333Source
#guard roundTrip lEqualsP373 373 lEqualsP373Source
#guard roundTrip lEqualsNl415 415 lEqualsNl415Source
#guard roundTrip linearMatrixMultiply494 494 linearMatrixMultiply494Source
#guard (riemann744.map NamedTable.render).toOption == some riemann744Source

#guard riesel45StateNames.length == 45
#guard riesel45StateNames[0]? == some "S"
#guard riesel45StateNames[10]? == some "H"

#guard (IndexedTable.parse 2 1 none "1:L:1\n---\n").isNone
#guard (IndexedTable.parse 2 1 none "0:R:2\n---\n").isNone
#guard (IndexedTable.parse 2 1 (some 1) "0:R:1\n---\n").isNone
#guard (IndexedTable.parse 2 1 (some 2) "0:R:2\n").isNone
#guard (IndexedTable.parse 1 2 none "0:R:0\n").isNone

private def snapshot {states symbols : Nat} [Inhabited (Fin states)] [Inhabited (Fin symbols)]
    (m : Machine (Fin states) (Fin symbols)) (t : Nat) : Option (Nat × Int × List Nat) :=
  (m.runFrom t Machine.initial).map fun c =>
    (c.state.val, c.head, (List.range 5).map fun i => (c.tape.nth ((i : Int) - 2)).val)

-- Checkpoints from independent sparse-tape interpreters driven by the published tables.
private def zf192Snapshot (t : Nat) : Option (Nat × Int × List Nat) :=
  zf192.bind fun table => snapshot table.toMachine t

#guard zf192Snapshot 1 == some (1, -1, [0, 0, 0, 1, 0])
#guard zf192Snapshot 8 == some (17, -4, [1, 1, 0, 0, 0])
#guard zf192Snapshot 64 == some (129, -18, [0, 1, 0, 0, 0])
#guard zf192Snapshot 512 == some (51, -34, [1, 1, 1, 1, 1])

private def zf192Terminal : Option (Bool × Bool × Int × Nat) := do
  let table ← zf192
  let start : Config (Fin 192) (Fin 2) := ⟨0, 0, Turing.Tape.mk₁ [1]⟩
  let physical ← table.toPhysicalMachine.step (NamedTable.workingConfig start)
  return (table.toMachine.haltWithinFrom 1 start == some 1,
    physical.state.isNone, physical.head, (physical.tape.nth (-1)).val)

#guard zf192Terminal == some (true, true, 1, 1)

private def collatzEvents (entry : Bool) (t : Nat) : Option (List Nat) :=
  collatzBeeper.map fun ⟨_, m⟩ =>
    (List.range t).filter (if entry then beepOnEntry m Machine.initial else m.beepAt)

#guard collatzEvents true 175 == some [5, 16, 25, 149, 160, 171]
#guard collatzEvents false 175 == some [6, 17, 26, 150, 161, 172]
#guard collatz17BeepingPoint.map (·.beepAt 6) == some true
#guard zf192HaltingPoint.isSome

#guard bitChanger23.length == 25
#guard boolfuck24.length == 24
#guard fractranHydraLike.length == 11

#print axioms IndexedTable.step_eq_filter_physical
#print axioms zf192_step_eq_filter_physical
#print axioms eventuallySilent_iff_entry
#print axioms beepOnEntry_succ
#print axioms collatz_entry_exit

end Silmaril.Computability.BusyBeaver.Cryptids
