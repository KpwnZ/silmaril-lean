module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClassMaps.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.ClassMaps

/-! # Uniformity for packed class maps at one payload type -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.ClassMaps

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory (ofType iterate)
open Paper.WithCaseBind.BitQuery (signature)

variable {K L : Nat} {X Y : Ty Empty}
local notation "Obj" => ofType (τ := Ty Empty) (Φ := signature.Instr)
local notation "Proj" => WithPhaseUniformity.projection (τ := Ty Empty) (Φ := signature.Instr) false

noncomputable def packedMap (f : Fin (K+1) → Fin (L+1)) : Obj (Tags X K) ⟶ Obj (Tags X L) :=
  tagMap f

theorem packedMap_at (f : Fin (K+1) → Fin (L+1)) (i : Fin (K+1)) :
    tag i ≫ packedMap (X := X) f = tag (f i) :=
  tag_map_at f i

theorem packed_ext {T : Paper.TypeCategory (τ := Ty Empty) signature.Instr} {f g : Obj (Tags X K) ⟶ T}
    (h : ∀ i, tag i ≫ f = tag i ≫ g) : f = g :=
  tag_ext h

/-- A nonsurjective map is completed by adjoining a copy of the target
dispatcher. Re-entry from the original summand stays in that summand,
so the added target copy only supplies a section for the class fold. -/
theorem packedMap_uniform (f : Fin (K+1) → Fin (L+1))
    (g : Obj (Tags X K) ⟶ Obj Y ⨿ Obj (Tags X K)) (h : Obj (Tags X L) ⟶ Obj Y ⨿ Obj (Tags X L))
    (square : g ≫ coprod.map (𝟙 _) (packedMap f) = packedMap f ≫ h) :
    (Proj).map (iterate g) = (Proj).map (packedMap f ≫ iterate h) :=
  tag_uniform_any f g h square

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.ClassMaps
