module

public import Silmaril.Automata.CA.Life.Universality.Defs
public import LeanTheory.Kernel.Life
import Silmaril.Automata.CA.Life.Thms
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

public section
namespace Silmaril.Automata.CA.Life.UniversalityProofs

theorem populationPattern_toConfig (cells : Finset Cell) :
    (populationPattern cells).toConfig = populationConfig cells := by
  funext p
  rw [Bool.eq_iff_iff, Pattern.toConfig, populationConfig, decide_eq_true_iff, decide_eq_true_iff]
  simp only [populationPattern, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact hq
  · intro h
    exact ⟨toLex p, ⟨p, h, rfl⟩, rfl⟩

private theorem neighbors_toFinset (p : Cell) :
    (moore.map p.add).toFinset = LeanTheory.Life.nbrs p := by
  obtain ⟨x, y⟩ := p
  ext ⟨u, v⟩
  simp only [List.mem_toFinset, List.mem_map, LeanTheory.Life.mem_nbrs]
  constructor
  · rintro ⟨⟨a, b⟩, h, e⟩
    simp only [mem_moore, Cell.add, ne_eq, Prod.mk.injEq] at h e ⊢
    omega
  · intro h
    refine ⟨(u - x, v - y), ?_, ?_⟩
    · simp only [mem_moore, ne_eq, Prod.mk.injEq] at h ⊢
      omega
    · simp only [Cell.add, Prod.mk.injEq]
      omega

private theorem add_injective (p : Cell) : Function.Injective p.add := by
  intro a b h
  obtain ⟨ax, ay⟩ := a
  obtain ⟨bx, by'⟩ := b
  simp only [Cell.add, Prod.mk.injEq] at h ⊢
  omega

theorem step_populationConfig (cells : Finset Cell) :
    populationConfig (LeanTheory.Life.conway.step cells) =
      rule.toRule.step (populationConfig cells) := by
  funext ⟨x, y⟩
  have count : liveNeighbors (populationConfig cells) (x, y) =
      LeanTheory.Life.liveNbrs cells (x, y) := by
    rw [LeanTheory.Life.liveNbrs, ← neighbors_toFinset,
      (moore_nodup.map (add_injective (x, y))).card_eq_countP]
    rfl
  rw [Bool.eq_iff_iff, populationConfig, decide_eq_true_iff, step_eq, count,
    LeanTheory.Life.Rule.mem_step]
  by_cases alive : (x, y) ∈ cells <;>
    simp [LeanTheory.Life.conway, populationConfig, nextState, alive, or_comm]

theorem evolve_populationConfig (ticks : Nat) (cells : Finset Cell) :
    populationConfig (LeanTheory.Life.conway.evolve ticks cells) =
      rule.toRule.evolve ticks (populationConfig cells) := by
  induction ticks with
  | zero => rfl
  | succ ticks ih =>
    rw [LeanTheory.Life.Rule.evolve_succ, step_populationConfig, ih, Rule.evolve]

theorem evolve_populationPattern (ticks : Nat) (cells : Finset Cell) :
    ((populationPattern cells).evolve rule ticks).toFinset =
      LeanTheory.Life.conway.evolve ticks cells := by
  ext p
  have h : ((populationPattern cells).evolve rule ticks).toConfig =
      populationConfig (LeanTheory.Life.conway.evolve ticks cells) := by
    rw [Pattern.evolve_toConfig, populationPattern_toConfig, evolve_populationConfig]
  simpa [Pattern.toConfig, populationConfig, List.mem_toFinset] using
    (Bool.eq_iff_iff.1 (congrFun h p))

end Silmaril.Automata.CA.Life.UniversalityProofs
