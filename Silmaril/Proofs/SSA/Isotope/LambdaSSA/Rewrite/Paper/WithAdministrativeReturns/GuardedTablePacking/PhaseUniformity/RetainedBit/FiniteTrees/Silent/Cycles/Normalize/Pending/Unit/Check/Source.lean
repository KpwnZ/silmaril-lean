module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Source.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Source

variable {K L m : Nat}

theorem compile_observe_proof (t : Table K m) (q : Bool) :
    observe t.source q = observe (Outline.compile t t.start).enter q :=
  observe_eq_of_valid (WithPhaseUniformity.valid_of_eqv false
    (Outline.compile_replay t t.start) t.source_typed.hasType
    ((Outline.compile t t.start).table.enter_typed _).hasType) q

theorem compare_observe_proof (t : Table K m) (u : Table L m) :
    compare t u = true ↔ ∀ q, observe t.source q = observe u.source q := by
  unfold compare
  rw [Check.compare_eq_true_iff_observe]
  exact forall_congr' (fun q => by simp only [compile_observe_proof t q, compile_observe_proof u q, Outline.Compiled.enter])

theorem witness_sound_proof {t : Table K m} {u : Table L m} {w : Witness m}
    (found : counterexample t u = some w) : w.DistinguishesRegions t.source u.source := by
  unfold counterexample at found
  have separates := Check.counterexample_sound found
  simpa only [Witness.Distinguishes, Witness.DistinguishesRegions, compile_observe_proof t w.input,
    compile_observe_proof u w.input, Outline.Compiled.enter] using separates

theorem rejection_witness_proof (t : Table K m) (u : Table L m) :
    compare t u = false ↔ ∃ w, counterexample t u = some w ∧ w.DistinguishesRegions t.source u.source := by
  constructor
  · intro rejected
    unfold compare at rejected
    obtain ⟨w, found, _⟩ := Check.compare_eq_false_iff_counterexample.1 rejected
    exact ⟨w, found, witness_sound_proof found⟩
  · rintro ⟨w, found, _⟩
    unfold compare
    exact Check.compare_eq_false_iff_counterexample.2 ⟨w, found, Check.counterexample_sound found⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Source
