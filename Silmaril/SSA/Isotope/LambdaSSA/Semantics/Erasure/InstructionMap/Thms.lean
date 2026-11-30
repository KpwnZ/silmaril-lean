module

public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Semantics.Erasure.InstructionMap

public section

namespace Silmaril.Isotope.LambdaSSA.Semantics.Erasure

open Silmaril.Elgot (Iterate)
open Interaction (Transfer)

universe u v w z

/-- Literal instruction mapping commutes with primitive precomposition
in erased evaluation. The exact CFG positions and loop states are shared. -/
theorem region_mapInstr {M : Type u → Type w} [Monad M] [Iterate M]
    {Φ : Type v} {Ψ : Type z} {A : Type u} (f : Φ → Ψ) (raw : Primitive M Ψ A)
    (badTerm : M (Value A)) (badRegion : M (Transfer A)) (env : Env A) (r : Region Φ) :
    region badTerm badRegion raw env (r.mapInstr f) =
      region badTerm badRegion (raw ∘ f) env r :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Erasure.region_mapInstr f raw badTerm badRegion env r

end Silmaril.Isotope.LambdaSSA.Semantics.Erasure
