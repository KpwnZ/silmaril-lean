module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Thms

/-! # Positional packed tags at any common payload type -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.ClassMaps

open CategoryTheory
open Paper.TypeCategory (ofType ofRegion)
open Paper.WithCaseBind.BitQuery (signature)

variable {K : Nat} {X : Ty Empty}

abbrev Tags (X : Ty Empty) (K : Nat) := packedExitType (List.ofFn (fun _ : Fin (K+1) => X))

theorem atPos (i : Fin (K+1)) : At (List.ofFn (fun _ : Fin (K+1) => X)) i.val X :=
  SSA.FiniteSum.at_ofFn _ i

noncomputable abbrev tag (i : Fin (K+1)) :
    ofType (Φ := signature.Instr) X ⟶ ofType (Tags X K) :=
  ofRegion (tagAt_typed (atPos i))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.ClassMaps
