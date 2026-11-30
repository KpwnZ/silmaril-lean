module

public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Defs
public import Silmaril.Semantics.Elgot.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Semantics.Erasure.Embedding

/-! # Erased LambdaSSA evaluation along Elgot embeddings -/

public section

namespace Silmaril.Isotope.LambdaSSA.Semantics.Erasure

open Silmaril.Elgot (Embedding Iterate)
open Interaction (Transfer)

universe u v w z

/-- A monad embedding preserving the chosen iteration commutes with erased
evaluation of the literal region, including the same positional dispatcher. -/
theorem region_embedding {M : Type u → Type v} {N : Type u → Type w} [Monad M] [Monad N]
    [Iterate M] [Iterate N] {A : Type u} {Φ : Type z} (e : Embedding M N)
    (badTerm : M (Value A)) (badRegion : M (Transfer A)) (raw : Primitive M Φ A)
    (env : Env A) (r : Region Φ) :
    e.map (region badTerm badRegion raw env r) =
      region (e.map badTerm) (e.map badRegion) (fun op x => e.map (raw op x)) env r :=
  region_embedding_proof e badTerm badRegion raw env r

end Silmaril.Isotope.LambdaSSA.Semantics.Erasure
