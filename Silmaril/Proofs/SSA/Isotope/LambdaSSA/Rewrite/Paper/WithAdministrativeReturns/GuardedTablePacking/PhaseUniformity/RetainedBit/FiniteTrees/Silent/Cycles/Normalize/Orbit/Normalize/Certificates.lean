module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

variable {K m : Nat}

theorem landed_not_diverges {t : Table K m} {s : State K} {n : Nat} {l : Landing K m}
    (lands : (OrbitResult.landed n l).Correct t s) : ¬t.Diverges s := by
  intro divergent
  obtain ⟨v, hv⟩ := divergent n
  rw [lands.2] at hv
  cases hv

theorem computed_marks_proof (t : Table K m) (s : State K) :
    (t.classifySilent s).spins = true ↔ t.Diverges s := by
  have correct := t.classifySilent_correct s
  cases e : t.classifySilent s with
  | landed n l => rw [e] at correct; simp [OrbitResult.spins, landed_not_diverges correct]
  | repeated i j v => rw [e] at correct; simp [OrbitResult.spins, OrbitResult.repeated_diverges correct]

theorem diverges_after_hop {t : Table K m} {s v : State K}
    (hop : t.silentStep s = .inr v) : t.Diverges s ↔ t.Diverges v := by
  constructor
  · intro divergent n
    rw [← t.orbit_after_hop hop n]
    exact divergent (n+1)
  · intro divergent n
    cases n with
    | zero => exact ⟨v, hop⟩
    | succ n => rw [t.orbit_after_hop hop n]; exact divergent n

theorem computed_closed_proof (t : Table K m) (s : State K)
    (marked : (t.classifySilent s).spins = true) :
    ∃ v, t.silentStep s = .inr v ∧ (t.classifySilent v).spins = true := by
  have divergent := (computed_marks_proof t s).1 marked
  obtain ⟨v, hop⟩ := divergent 0
  exact ⟨v, hop, (computed_marks_proof t v).2 ((diverges_after_hop hop).1 divergent)⟩

theorem classify_of_landing {t : Table K m} {s : State K} {n : Nat} {l : Landing K m}
    (lands : (OrbitResult.landed n l).Correct t s) : t.classifySilent s = .landed n l := by
  have correct := t.classifySilent_correct s
  cases e : t.classifySilent s with
  | landed j r =>
    rw [e] at correct
    obtain ⟨rfl, rfl⟩ := OrbitResult.landing_unique correct lands
    rfl
  | repeated i j v => rw [e] at correct; exact (landed_not_diverges lands (OrbitResult.repeated_diverges correct)).elim

theorem landing_after_hop {t : Table K m} {s v : State K} {n : Nat} {l : Landing K m}
    (hop : t.silentStep s = .inr v)
    (lands : (OrbitResult.landed (n+1) l).Correct t s) :
    (OrbitResult.landed n l).Correct t v := by
  constructor
  · intro j lt
    rw [← t.orbit_after_hop hop j]
    exact lands.1 (j+1) (Nat.succ_lt_succ lt)
  · rw [← t.orbit_after_hop hop n]
    exact lands.2

theorem computed_distance_falls_proof (t : Table K m) (s v : State K)
    (finite : ¬t.Diverges s) (hop : t.silentStep s = .inr v) :
    (t.classifySilent v).distance < (t.classifySilent s).distance := by
  have correct := t.classifySilent_correct s
  cases e : t.classifySilent s with
  | repeated i j w => rw [e] at correct; exact (finite (OrbitResult.repeated_diverges correct)).elim
  | landed n l =>
    rw [e] at correct
    cases n with
    | zero =>
      have hits : t.silentStep s = .inl l := correct.2
      rw [hop] at hits
      cases hits
    | succ n =>
      rw [classify_of_landing (landing_after_hop hop correct)]
      exact Nat.lt_succ_self n

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
