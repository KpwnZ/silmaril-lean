module

public import Silmaril.SSA.RVSDG.Institution.Imports.Defs
public import Silmaril.SSA.RVSDG.Institution.Thms

/-! # The RVSDG equation institution restricted to named imports -/

public section

namespace Silmaril.SSA.RVSDG.Institution.Imports

open CategoryTheory Silmaril.Logic.Institution

universe u v w
variable {V S : Type u} {A B : Signature.{u, v} V S}

/-- A translated equation holds precisely when the original holds in the reduct. -/
theorem Equation.satisfaction (f : A ⟶ B) (e : Equation A) (m : Model.{u, v, w} B) :
    (Equation.map f e).Holds m ↔ e.Holds (reduct f m) :=
  Institution.Equation.satisfaction (Signature.Hom.opcodeMap f) e m

/-- Reindex the RVSDG room functor along the import signature functor. -/
@[expose] def inst (V S : Type u) :
    Inst.{max u (v + 1), max u v, max u v, max u v (w + 1), max u v (w + 1)} where
  Sign := Signature.{u, v} V S
  I := Signature.toRVSDG V S ⋙ (Institution.inst.{u, v, w} V S).I

end Silmaril.SSA.RVSDG.Institution.Imports
