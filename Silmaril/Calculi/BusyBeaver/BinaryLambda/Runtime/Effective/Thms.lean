module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Runtime.Thms
public import Mathlib.Computability.Halting
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.EffectiveRuntime

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

/-- A computable bounded halt test and a computable translation of fixed-input halting
to closed BLC programs would rule out a computable upper bound on `busyBeaver`.
The translation must preserve and reflect halting. -/
theorem not_computable_busyBeaver_bound {input : Nat} {compile : Nat.Partrec.Code → List Bool}
    (compileComputable : Computable compile)
    (compileExact : ∀ code, ∃ term, decode (compile code) = some term ∧ Closed term ∧
      ((code.eval input).Dom ↔ Halts term))
    (boundedComputable : Computable (fun query : List Bool × Nat =>
      (haltBitsWithin query.2 query.1).isSome))
    {bound : Nat → Nat} (upper : ∀ n, busyBeaver n ≤ bound n) : ¬ Computable bound :=
  Proofs.not_computable_busyBeaver_bound compileComputable compileExact boundedComputable upper

end Silmaril.Calculi.BusyBeaver.BinaryLambda
