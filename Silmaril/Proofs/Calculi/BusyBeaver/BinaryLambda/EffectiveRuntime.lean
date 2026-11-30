module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Runtime.Defs
public import Mathlib.Computability.Halting
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Runtime.Thms
import Mathlib.Computability.Primrec.List

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs

theorem not_computable_busyBeaver_bound {input : Nat} {compile : Nat.Partrec.Code → List Bool}
    (compileComputable : Computable compile)
    (compileExact : ∀ code, ∃ term, decode (compile code) = some term ∧ Closed term ∧
      ((code.eval input).Dom ↔ Halts term))
    (boundedComputable : Computable (fun query : List Bool × Nat =>
      (haltBitsWithin query.2 query.1).isSome))
    {bound : Nat → Nat} (upper : ∀ n, busyBeaver n ≤ bound n) : ¬ Computable bound := by
  intro boundComputable
  let query (code : Nat.Partrec.Code) := (compile code, bound (compile code).length)
  have queryComputable : Computable query :=
    compileComputable.pair (boundComputable.comp (Primrec.list_length.to_comp.comp compileComputable))
  have testComputable : Computable (fun code => (haltBitsWithin (query code).2 (query code).1).isSome) :=
    boundedComputable.comp queryComputable
  have pred : ComputablePred (fun code => (haltBitsWithin (query code).2 (query code).1).isSome = true) :=
    Computable.computablePred (testComputable.of_eq fun code => by
      cases (haltBitsWithin (query code).2 (query code).1).isSome <;> rfl)
  refine ComputablePred.halting_problem input (pred.of_eq fun code => ?_)
  obtain ⟨term, decoded, _, exactHalting⟩ := compileExact code
  change (haltBitsWithin (bound (compile code).length) (compile code)).isSome = true ↔ _
  rw [haltBitsWithin_of_busyBeaver_le_iff le_rfl (upper (compile code).length)]
  constructor
  · rintro ⟨candidate, candidateDecoded, halts⟩
    have same : term = candidate := Option.some.inj (decoded.symm.trans candidateDecoded)
    exact exactHalting.mpr (same ▸ halts)
  · intro halts
    exact ⟨term, decoded, exactHalting.mp halts⟩

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs
