module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Scan

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

variable {K m : Nat}

theorem Table.scanSilent_spec (t : Table K m) (s : State K) :
    ∃ r, t.scanSilent s = some r ∧ r.Correct t s :=
  scan_spec_proof t s

theorem Table.scanSilent_has_result (t : Table K m) (s : State K) : (t.scanSilent s).isSome :=
  (t.scanSilent_spec s).elim (fun r h => by rw [h.1]; rfl)

/-- The bounded scanner always returns a result. This accessor uses
the checked finite bound and supplies no fallback outcome. -/
@[expose] def Table.classifySilent (t : Table K m) (s : State K) : OrbitResult K m :=
  (t.scanSilent s).get (t.scanSilent_has_result s)

theorem Table.classifySilent_correct (t : Table K m) (s : State K) :
    (t.classifySilent s).Correct t s := by
  obtain ⟨r,eq,correct⟩ := t.scanSilent_spec s
  simpa [Table.classifySilent,eq] using correct

theorem OrbitResult.repeated_diverges {t : Table K m} {s v : State K} {i j : Nat}
    (h : (OrbitResult.repeated i j v : OrbitResult K m).Correct t s) : t.Diverges s :=
  repeated_diverges_proof h

theorem OrbitResult.landing_unique {t : Table K m} {s : State K} {n n' : Nat} {l l' : Landing K m}
    (a : (OrbitResult.landed n l).Correct t s) (b : (OrbitResult.landed n' l').Correct t s) :
    n = n' ∧ l = l' :=
  landing_unique_proof a b

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
