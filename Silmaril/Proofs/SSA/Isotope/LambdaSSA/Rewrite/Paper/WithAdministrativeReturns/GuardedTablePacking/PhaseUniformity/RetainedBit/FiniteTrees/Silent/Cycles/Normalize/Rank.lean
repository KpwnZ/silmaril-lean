module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Thms
import Mathlib.Data.Nat.Find

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles

variable {K m N : Nat}

private theorem landing {t : Table K m} {s : State K} (h : ¬ t.Diverges s) :
    ∃ n r, t.silentStep (t.orbit s n) = .inl r :=
  (t.orbit_classification s).elim id (fun d => (h d.1).elim)

private noncomputable def distance (t : Table K m) (s : State K) : Nat := by
  classical
  exact if h : ¬t.Diverges s then Nat.find (landing h) else 0

private theorem next_finite {t : Table K m} {s v : State K} (e : t.silentStep s = .inr v)
    (hs : ¬t.Diverges s) : ¬t.Diverges v := by
  intro hv
  apply hs
  intro n
  cases n with
  | zero => exact ⟨v,e⟩
  | succ n => rw [t.orbit_after_hop e n]; exact hv n

private theorem distance_falls {t : Table K m} {s v : State K} (hs : ¬t.Diverges s)
    (e : t.silentStep s = .inr v) : distance t v < distance t s := by
  classical
  have hv := next_finite e hs
  simp only [distance, dite_eq_left hs, dite_eq_left hv]
  obtain ⟨r,he⟩ := Nat.find_spec (landing hs)
  generalize hn : Nat.find (landing hs) = n at he ⊢
  cases n with
  | zero => rw [show t.orbit s 0 = s from rfl, e] at he; cases he
  | succ n =>
    rw [t.orbit_after_hop e n] at he
    exact Nat.lt_succ_of_le (Nat.find_min' (landing hv) ⟨r,he⟩)

theorem distance_rank_falls_proof {t : Table K m} (c : Closed t)
    (exactMark : ∀ s, c.marked s = true ↔ t.Diverges s)
    (d : State K → Nat)
    (falls : ∀ s v, ¬t.Diverges s → t.silentStep s = .inr v → d v < d s)
    (i j : Fin (count K+1)) (b : Bool) (hne : i ≠ 0)
    (edge : c.row i = .stop (.jump j b)) :
    distanceRank d j <
      distanceRank d i := by
  induction i using Fin.cases with
  | zero => exact (hne rfl).elim
  | succ k =>
    let s := residualState k
    have hplan : ∃ v, t.plan s = .stop (.jump v.1 v.2) ∧ j = c.index v := by
      change mapPlan c.map (t.plan s) = .stop (.jump j b) at edge
      cases hp : t.plan s with
      | ask op q a b' c' d => rw [hp] at edge; cases edge
      | stop a =>
        cases a with
        | exit out q => rw [hp] at edge; cases edge
        | jump dest q =>
          simp only [hp, mapPlan, Closed.map, Plan.stop.injEq, Transfer.jump.injEq] at edge
          exact ⟨(dest,q),rfl,edge.1.symm⟩
    obtain ⟨v,hp,rfl⟩ := hplan
    have he : t.silentStep s = .inr v := by simp [Table.silentStep, hp]
    change distanceRank d (c.index v) < d s + 1
    cases hm : c.marked v with
    | true => simp [distanceRank, Closed.index, hm]
    | false =>
      have hs : ¬t.Diverges s := by
        intro hd
        obtain ⟨w,hw,hmark⟩ := c.closed s ((exactMark s).2 hd)
        rw [he] at hw
        cases hw
        simp [hm] at hmark
      simpa [distanceRank, Closed.index, hm, residualState_index] using Nat.succ_lt_succ (falls s v hs he)

noncomputable def ranked_closed_proof {t : Table K m} (c : Closed t)
    (exactMark : ∀ s, c.marked s = true ↔ t.Diverges s) : RankedHops c.row :=
  ⟨rfl, distanceRank (distance t),
    distance_rank_falls_proof c exactMark (distance t) (fun _ _ => distance_falls)⟩

theorem ranked_at_zero_proof {t : Table K m} (c : Closed t)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s) :
    (ranked_closed_proof c marks).rank 0 = 0 := by rfl

theorem ranked_at_landing_proof {t : Table K m} (c : Closed t)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s) (s : State K) {n : Nat} {l : Landing K m}
    (before : ∀ j < n, ∃ v, t.silentStep (t.orbit s j) = .inr v)
    (hits : t.silentStep (t.orbit s n) = .inl l) :
    (ranked_closed_proof c marks).rank (residualIndex s).succ = n+1 := by
  classical
  have finite : ¬t.Diverges s := by
    intro h
    obtain ⟨v,hv⟩ := h n
    rw [hits] at hv
    cases hv
  have lower : Nat.find (landing finite) ≤ n := Nat.find_min' (landing finite) ⟨l,hits⟩
  have upper : n ≤ Nat.find (landing finite) := by
    by_contra notLe
    obtain ⟨r,hr⟩ := Nat.find_spec (landing finite)
    obtain ⟨v,hv⟩ := before (Nat.find (landing finite)) (by omega)
    rw [hr] at hv
    cases hv
  simp only [ranked_closed_proof, distanceRank, Fin.cases_succ, residualState_index, distance, dite_eq_left finite,
    Nat.le_antisymm lower upper]

theorem ranked_at_divergence_proof {t : Table K m} (c : Closed t)
    (marks : ∀ s, c.marked s = true ↔ t.Diverges s) (s : State K) (runs : t.Diverges s) :
    (ranked_closed_proof c marks).rank (residualIndex s).succ = 1 := by
  classical
  simp [ranked_closed_proof, distanceRank, distance, runs]

theorem resolve_zero_proof {rows : Fin (N+1) → Plan N m} (h : RankedHops rows) :
    h.resolve 0 = .jump 0 := by rw [RankedHops.resolve, dite_eq_left rfl]

private theorem resolve_nonzero_proof {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    {i : Fin (N+1)} (nz : i ≠ 0) :
    h.resolve i = match rows i with
    | .ask .. => .jump i
    | .stop (.exit e b) => .exit e b
    | .stop (.jump j _) => h.resolve j := by
  rw [RankedHops.resolve, dite_eq_right nz]
  cases hp : rows i with
  | ask op q a b c d => rfl
  | stop a => cases a <;> rfl

theorem resolve_ask_proof {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    {i : Fin (N+1)} (nz : i ≠ 0) {op q : Bool} {a b c d : Plan N m}
    (row : rows i = .ask op q a b c d) : h.resolve i = .jump i := by rw [resolve_nonzero_proof h nz, row]

theorem resolve_exit_proof {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    {i : Fin (N+1)} (nz : i ≠ 0) {e : Fin m} {b : Bool}
    (row : rows i = .stop (.exit e b)) : h.resolve i = .exit e b := by rw [resolve_nonzero_proof h nz, row]

theorem resolve_hop_proof {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    {i : Fin (N+1)} (nz : i ≠ 0) {j : Fin (N+1)} {b : Bool}
    (row : rows i = .stop (.jump j b)) : h.resolve i = h.resolve j := by rw [resolve_nonzero_proof h nz, row]

theorem resolved_jump_proof {rows : Fin (N+1) → Plan N m} (h : RankedHops rows)
    {i j : Fin (N+1)} (e : h.resolve i = .jump j) :
    j = 0 ∨ ∃ op q a b c d, rows j = .ask op q a b c d := by
  induction i using (measure h.rank).wf.induction with
  | h i ih =>
    by_cases hz : i = 0
    · subst i
      rw [resolve_zero_proof] at e
      exact Or.inl (ResidualAction.jump.inj e).symm
    · rw [RankedHops.resolve, dite_eq_right hz] at e
      split at e
      · rename_i op q a b c d hp
        have same := ResidualAction.jump.inj e
        exact Or.inr ⟨op,q,a,b,c,d,same ▸ hp⟩
      · cases e
      · rename_i k b hp
        exact ih k (h.falls i k b hz hp) e

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles
