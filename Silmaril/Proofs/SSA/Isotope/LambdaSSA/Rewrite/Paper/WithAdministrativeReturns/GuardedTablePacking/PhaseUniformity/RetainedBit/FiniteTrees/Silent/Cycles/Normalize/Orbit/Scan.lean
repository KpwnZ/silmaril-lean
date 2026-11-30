module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Orbit.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

variable {K m : Nat}

theorem orbit_next (t : Table K m) {s v : State K} {n : Nat}
    (hop : t.silentStep (t.orbit s n) = .inr v) : t.orbit s (n+1) = v := by
  simp only [Table.orbit, Function.iterate_succ_apply']
  change t.advance (t.orbit s n) = v
  simp [Table.advance, hop]

private theorem orbit_add (t : Table K m) (s : State K) (n k : Nat) :
    t.orbit s (k+n) = t.orbit (t.orbit s n) k := by
  simp only [Table.orbit, Function.iterate_add_apply]

private theorem history_bound (history : List (State K)) (distinct : history.Nodup) :
    history.length ≤ count K := by
  let pick (j : Fin history.length) : Fin (count K) := residualIndex history[j]
  have inj : Function.Injective pick := by
    intro i j eq
    have same := congrArg (residualState (K := K)) eq
    simp only [pick, residualState_index] at same
    exact Fin.ext (distinct.getElem_inj.1 same)
  simpa using Fintype.card_le_of_injective pick inj

private theorem scan_with_history (t : Table K m) (start : State K)
    (fuel : Nat) (history : List (State K)) (current : State K)
    (within : count K < history.length + fuel) (distinct : history.Nodup)
    (visited : ∀ j (h : j < history.length), history[j] = t.orbit start j)
    (pure : SilentUntil t start history.length)
    (atCurrent : t.orbit start history.length = current) :
    ∃ result, scanOrbit t fuel history current = some result ∧ result.Correct t start := by
  induction fuel generalizing history current with
  | zero =>
    have := history_bound history distinct
    omega
  | succ k ih =>
    rw [scanOrbit]
    by_cases has : current ∈ history
    · rw [ite_eq_left has]
      have lt := List.idxOf_lt_length_iff.2 has
      have seenAt : t.orbit start (history.idxOf current) = current :=
        (visited _ lt).symm.trans (List.getElem_idxOf lt)
      exact ⟨_,rfl,pure,lt,seenAt,atCurrent⟩
    · rw [ite_eq_right has]
      cases e : t.silentStep current with
      | inl l => exact ⟨_,rfl,pure,atCurrent ▸ e⟩
      | inr v =>
        have size : (history ++ [current]).length = history.length + 1 := by simp
        apply ih (history ++ [current]) v
        · rw [size]; omega
        · refine List.nodup_append.2 ⟨distinct, by simp, ?_⟩
          intro x hx y hy same
          subst x
          obtain rfl := List.mem_singleton.1 hy
          exact has hx
        · intro j lt
          by_cases before : j < history.length
          · exact (List.getElem_append_left before).trans (visited j before)
          · have equal : j = history.length := by rw [size] at lt; omega
            subst j
            rw [List.getElem_append_right (Nat.le_refl _)]
            simpa using atCurrent.symm
        · intro j lt
          rw [size] at lt
          by_cases before : j < history.length
          · exact pure j before
          · have equal : j = history.length := by omega
            exact ⟨v,by rw [equal,atCurrent]; exact e⟩
        · rw [size]
          exact orbit_next t (atCurrent ▸ e)

theorem scan_spec_proof (t : Table K m) (s : State K) :
    ∃ r, t.scanSilent s = some r ∧ r.Correct t s := by
  apply scan_with_history t s _ [] s (by simp) (by simp)
  · intro j lt; simp at lt
  · intro j lt; simp at lt
  · rfl

theorem repeated_diverges_proof {t : Table K m} {s v : State K} {i j : Nat}
    (seenAt : (OrbitResult.repeated i j v : OrbitResult K m).Correct t s) : t.Diverges s := by
  obtain ⟨before,lt,early,late⟩ := seenAt
  have equal : t.orbit s i = t.orbit s j := early.trans late.symm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < j
    · exact before n small
    · have first : n-j+i < n := by omega
      have shift : t.orbit s (n-j+i) = t.orbit s n := by
        rw [orbit_add, equal, ← orbit_add]
        congr 1
        omega
      rw [← shift]
      exact ih _ first

theorem landing_unique_proof {t : Table K m} {s : State K} {n n' : Nat} {l l' : Landing K m}
    (a : (OrbitResult.landed n l).Correct t s) (b : (OrbitResult.landed n' l').Correct t s) :
    n = n' ∧ l = l' := by
  have nle : n ≤ n' := by
    by_contra he
    obtain ⟨v,hv⟩ := a.1 n' (by omega)
    rw [b.2] at hv
    cases hv
  have nle' : n' ≤ n := by
    by_contra he
    obtain ⟨v,hv⟩ := b.1 n (by omega)
    rw [a.2] at hv
    cases hv
  have same := Nat.le_antisymm nle nle'
  subst n'
  exact ⟨rfl,Sum.inl.inj (a.2.symm.trans b.2)⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
