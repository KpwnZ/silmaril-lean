module

public import Silmaril.Computability.BusyBeaver.Composition.Notation.Defs
public import Silmaril.Computability.BusyBeaver.Composition.Thms
public import Silmaril.Computability.BusyBeaver.Uniform.Thms

public section

namespace Silmaril.Computability.BusyBeaver

/-- Successful parses supply the operands of the typed composition. -/
theorem Program.composeParsed_eq (g : Gate) {left right : String} {p q : Program}
    (hp : Program.parse left = .ok p) (hq : Program.parse right = .ok q) :
    Program.composeParsed g left right = .ok (p.compose g q) := by
  rw [Program.composeParsed, hp, hq]
  rfl

/-- The canonical encodings of the operands and result obey the same blank-start halting law. -/
theorem TableCode.encode_compose_halts (g : Gate) (p q : Program) :
    (encode (p.compose g q)).Halts ↔ match g with
      | .both => (encode p).Halts ∧ (encode q).Halts
      | .either => (encode p).Halts ∨ (encode q).Halts := by
  cases g
  · exact (halts_encode (p.haltAnd q)).trans
      ((p.haltAnd_dom q).trans (and_congr (halts_encode p) (halts_encode q)).symm)
  · exact (halts_encode (p.haltOr q)).trans
      ((p.haltOr_dom q).trans (or_congr (halts_encode p) (halts_encode q)).symm)

end Silmaril.Computability.BusyBeaver
