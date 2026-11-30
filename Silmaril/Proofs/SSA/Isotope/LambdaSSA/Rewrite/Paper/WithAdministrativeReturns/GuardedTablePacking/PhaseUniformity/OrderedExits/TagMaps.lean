module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClassMaps.Thms

/-! # Finite class maps on the tags of the written headers -/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits

open CategoryTheory CategoryTheory.Limits
open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open Paper.TypeCategory (ofType ofRegion iterate)

set_option backward.isDefEq.respectTransparency false

local notation "Obj" => ofType (τ := Ty Empty) (Φ := signature.Instr)
local notation "Proj" => WithPhaseUniformity.projection (τ := Ty Empty) (Φ := signature.Instr) false

variable {K L : Nat}

/-- The inclusion of one Bit header into its packed state. -/
noncomputable abbrev tag (i : Fin (K+1)) : Obj Bit ⟶ Obj (BitTags K) := ofRegion (bitTag_typed i)

noncomputable abbrev tagMap (f : Fin (K+1) → Fin (L+1)) : Obj (BitTags K) ⟶ Obj (BitTags L) :=
  ClassMaps.packedMap (X := Bit) f

theorem tag_map_at (f : Fin (K+1) → Fin (L+1)) (i : Fin (K+1)) : tag i ≫ tagMap f = tag (f i) :=
  ClassMaps.packedMap_at f i

theorem bit_ext {T : Paper.TypeCategory (τ := Ty Empty) signature.Instr} {f g : Obj (BitTags K) ⟶ T}
    (h : ∀ i, tag i ≫ f = tag i ≫ g) : f = g :=
  ClassMaps.packed_ext (X := Bit) h

theorem tag_uniform_any {Y : Ty Empty} (f : Fin (K+1) → Fin (L+1))
    (g : Obj (BitTags K) ⟶ Obj Y ⨿ Obj (BitTags K)) (h : Obj (BitTags L) ⟶ Obj Y ⨿ Obj (BitTags L))
    (square : g ≫ coprod.map (𝟙 _) (tagMap f) = tagMap f ≫ h) :
    (Proj).map (iterate g) = (Proj).map (tagMap f ≫ iterate h) :=
  ClassMaps.packedMap_uniform f g h square

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.OrderedExits
