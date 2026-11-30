module

import Silmaril.SSA.RVSDG.Institution.Imports.Thms

/-! Compose a typed renaming and extension, then check a state equation in two models. -/

namespace Silmaril.SSA.RVSDG.Institution.Imports.Examples

open CategoryTheory Silmaril.Logic.Institution

private abbrev Ty := PortType Unit Unit
private abbrev snapshot : Ports Ty := [.state ()]
private abbrev result : Ports Ty := [.value ()]

private inductive Original where
  | step
  | stepTwice

private inductive Renamed where
  | advance
  | advanceTwice

private abbrev source : Signature Unit Unit := ⟨Original, fun _ => ⟨snapshot, snapshot⟩⟩
private abbrev renamed : Signature Unit Unit := ⟨Renamed, fun _ => ⟨snapshot, snapshot⟩⟩
private abbrev extended : Signature Unit Unit :=
  ⟨Sum Renamed Unit, fun
    | .inl _ => ⟨snapshot, snapshot⟩
    | .inr _ => ⟨snapshot, result⟩⟩

private def rename : source ⟶ renamed where
  mapName
    | .step => .advance
    | .stepTwice => .advanceTwice
  preservesProfile _ := rfl

private def includeRenamed : renamed ⟶ extended := ⟨Sum.inl, fun _ => rfl⟩

private abbrev migrate : source ⟶ extended := rename ≫ includeRenamed

example : Signature.Hom.opcodeMap migrate (source.call Original.step) =
    extended.call (.inl Renamed.advance) := rfl

private def equation : Equation source where
  args := snapshot
  outs := snapshot
  leftSigs := [snapshot, snapshot]
  rightSigs := [snapshot]
  lhs := (source.bind Original.step (past := []) (.cons (.arg .head) .nil) <|
    source.bind Original.step (.cons (.output (0 : Fin 1) .head) .nil) <|
    .ret (.cons (.output (1 : Fin 2) .head) .nil)).toGraph
  rhs := (source.bind Original.stepTwice (past := []) (.cons (.arg .head) .nil) <|
    .ret (.cons (.output (0 : Fin 1) .head) .nil)).toGraph

example : Equation.map migrate equation =
    Equation.map includeRenamed (Equation.map rename equation) :=
  Institution.Equation.map_comp (Signature.Hom.opcodeMap rename)
    (Signature.Hom.opcodeMap includeRenamed) equation

private def targetModel (twice : Nat) : Model extended :=
  Model.ofImports extended (fun _ => Nat) (fun _ => Nat) fun
    | .inl .advance, .cons n .nil => .cons (Nat.succ n) .nil
    | .inl .advanceTwice, .cons n .nil => .cons (Nat.add n twice) .nil
    | .inr (), .cons n .nil => .cons n .nil

private def entry (twice n : Nat) : Tuple (targetModel twice).Val snapshot :=
  .cons (t := (.state () : Ty)) n .nil

-- The extra import reads the snapshot into a value port.
example : (targetModel 2).run (extended.call (.inr ())) (entry 2 3) =
    .cons (t := (.value () : Ty)) (3 : Nat) .nil := rfl

private theorem holds : equation.Holds (reduct migrate (targetModel 2)) := by
  intro input
  change Tuple (targetModel 2).Val snapshot at input
  cases input with
  | cons n tail => cases tail; rfl

private theorem fails : ¬equation.Holds (reduct migrate (targetModel 3)) := by
  intro h
  have bad := h (entry 3 0)
  change entry 3 2 = entry 3 3 at bad
  cases bad

private abbrev importInst : Inst.{1, 0, 0, 1, 1} := inst Unit Unit

-- Check the satisfied translation through the institution's actual room map.
example : (importInst.I.obj extended).Sat (Discrete.mk (targetModel 2))
    ((importInst.I.map migrate).sen equation) :=
  ((importInst.I.map migrate).sat (Discrete.mk (targetModel 2)) equation).mpr holds

example : ¬(Equation.map migrate equation).Holds (targetModel 3) :=
  fun h => fails ((Equation.satisfaction migrate equation (targetModel 3)).mp h)

end Silmaril.SSA.RVSDG.Institution.Imports.Examples
