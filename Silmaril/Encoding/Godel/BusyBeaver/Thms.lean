module

public import Silmaril.Computability.BusyBeaver.Uniform.Thms
import Silmaril.Encoding.Godel.EffectiveHalting

public section

namespace Silmaril.Computability.BusyBeaver

/-- Nonhalting of the decoded, arbitrary-dimension table is not recursively enumerable. -/
theorem not_re_nonhalting : ¬ REPred (fun p : TableCode => ¬ p.Halts) :=
  Encoding.Godel.not_re_complement_of_halting_reduction (TableCode.halting_reduction 0)

/-- No total computable function on uniform codes can flip halting of decoded tables. -/
theorem no_code_halting_not (f : TableCode → TableCode) (hf : Computable f) :
    ¬ ∀ p, (f p).Halts ↔ ¬ p.Halts :=
  fun h => not_re_nonhalting (REPred.of_eq
    (show REPred (fun p => (f p).Halts) from Partrec.comp TableCode.halts_re hf) h)

/-- Requiring the complement law only on canonical inputs still rules out a total computable
code function. Outputs may use any uniform code. -/
theorem no_canonical_code_halting_not (f : TableCode → TableCode) (hf : Computable f) :
    ¬ ∀ p : Program, (f (TableCode.encode p)).Halts ↔ ¬ (TableCode.encode p).Halts :=
  fun h => no_code_halting_not (fun p => f p.normalize) (hf.comp TableCode.normalize_prim.to_comp)
    (fun p => (h p.decode).trans (not_congr (TableCode.halts_encode p.decode)))

/-- No total transformer on arbitrary-dimension typed tables with a computable realization
on the uniform codes can flip blank-start halting. -/
theorem no_computable_halting_not :
    ¬ ∃ f : Program → Program, TableComputable f ∧
      ∀ p, (f p).machine.haltTime.Dom ↔ ¬ p.machine.haltTime.Dom := by
  rintro ⟨f, ⟨g, hg, hdecode⟩, hflip⟩
  exact no_canonical_code_halting_not g hg fun p =>
    (Iff.of_eq (congrArg (fun q : Program => q.machine.haltTime.Dom) (hdecode p))).trans
      ((hflip p).trans (not_congr (TableCode.halts_encode p).symm))

end Silmaril.Computability.BusyBeaver
