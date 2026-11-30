module
public import Silmaril.Formats.Sqlite.Locking.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.Locking

open Silmaril.Formats.Sqlite.Locking

theorem conflicts_iff (h k : Hold) : h.conflicts k = !compatible h.level k.level := by
  rcases h with _ | _ | _ | _ | ⟨_ | _⟩ <;> rcases k with _ | _ | _ | _ | ⟨_ | _⟩ <;> decide

theorem conflicts_comm (a b : ByteLock) : a.conflicts b = b.conflicts a := by
  apply Bool.eq_iff_iff.2
  simp only [ByteLock.conflicts, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  constructor <;> rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ <;> exact ⟨⟨⟨h1.symm, h3⟩, h2⟩, h4.symm⟩

theorem conflicts_of_covers {a b c : ByteLock} (hab : a.covers b = true)
    (hbc : b.conflicts c = true) : a.conflicts c = true := by
  simp only [ByteLock.covers, ByteLock.conflicts, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at *
  obtain ⟨⟨⟨f1, s1⟩, s2⟩, m1⟩ := hab
  obtain ⟨⟨⟨f2, t1⟩, t2⟩, m2⟩ := hbc
  refine ⟨⟨⟨f1.trans f2, by omega⟩, by omega⟩, ?_⟩
  rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> simp_all

theorem step_covered (h : Hold) (r : Request) (ls : List ByteLock) (h' : Hold)
    (hs : step h r = some (ls, h')) : ∀ x ∈ held h', ∃ y ∈ held h ++ ls, y.covers x = true := by
  rcases h with _ | _ | _ | _ | ⟨_ | _⟩ <;> cases r <;> simp [step] at hs <;>
    obtain ⟨rfl, rfl⟩ := hs <;> decide

theorem unlock_covered (h : Hold) (hl : h.level ≠ .none) :
    ∀ x ∈ held .shared, ∃ y ∈ held h, y.covers x = true := by
  rcases h with _ | _ | _ | _ | ⟨_ | _⟩ <;> first | exact absurd rfl hl | decide

/-- No two connections hold conflicting record locks. -/
def Ok {ι : Type} (s : State ι) : Prop := ∀ i j, i ≠ j → (s i).conflicts (s j) = false

theorem conflicts_false_of_covered {xs ys zs : List ByteLock}
    (hcov : ∀ x ∈ xs, ∃ y ∈ ys, y.covers x = true)
    (hys : ∀ y ∈ ys, ∀ z ∈ zs, y.conflicts z = false) :
    ∀ x ∈ xs, ∀ z ∈ zs, x.conflicts z = false := by
  intro x hx z hz
  obtain ⟨y, hy, hc⟩ := hcov x hx
  cases e : x.conflicts z
  · rfl
  · have := hys y hy z hz; rw [conflicts_of_covers hc e] at this; cases this

theorem any_false {xs ys : List ByteLock} :
    (xs.any fun a => ys.any fun b => a.conflicts b) = false ↔
      ∀ x ∈ xs, ∀ y ∈ ys, x.conflicts y = false := by
  simp

theorem ok_set {ι : Type} [DecidableEq ι] {s : State ι} (hs : Ok s) (i : ι) (h : Hold)
    (hnew : ∀ j, j ≠ i → ∀ x ∈ held h, ∀ z ∈ held (s j), x.conflicts z = false) :
    Ok (s.set i h) := by
  intro a b hab
  simp only [State.set]
  by_cases ha : a = i
  · subst ha
    simp only [show ¬ b = a from Ne.symm hab, ↓reduceIte]
    exact any_false.2 (hnew b (Ne.symm hab))
  · by_cases hb : b = i
    · subst hb
      simp only [ha, ↓reduceIte]
      refine any_false.2 fun x hx z hz => ?_
      rw [conflicts_comm]; exact hnew a ha z hz x hx
    · simp only [ha, hb, ↓reduceIte]; exact hs a b hab

theorem ok_step {ι : Type} [DecidableEq ι] {s t : State ι} (hs : Ok s) (st : Step s t) : Ok t := by
  cases st with
  | acquire i r ls h hstep free =>
    refine ok_set hs i h fun j hj => ?_
    refine conflicts_false_of_covered (step_covered _ _ _ _ hstep) ?_
    intro y hy z hz
    rcases List.mem_append.1 hy with hy | hy
    · exact any_false.1 (hs i j (Ne.symm hj)) y hy z hz
    · exact free j hj y hy z hz
  | unlockShared i hi =>
    refine ok_set hs i _ fun j hj => ?_
    exact conflicts_false_of_covered (unlock_covered _ hi)
      (any_false.1 (hs i j (Ne.symm hj)))
  | unlockNone i => exact ok_set hs i _ fun _ _ x hx => by simp [held] at hx

theorem reachable_ok {ι : Type} [DecidableEq ι] {s : State ι} (h : Reachable s) : Ok s := by
  induction h with
  | init => intro i j _; rfl
  | step _ st ih => exact ok_step ih st

theorem reachable_compatible {ι : Type} [DecidableEq ι] {s : State ι} (h : Reachable s) {i j : ι}
    (hij : i ≠ j) : compatible (s i).level (s j).level = true := by
  have := reachable_ok h i j hij
  rw [conflicts_iff] at this
  simpa using this

theorem probe_blocked (h : Hold) :
    ([pendingRead, sharedRead].any fun a => (held h).any fun b => a.conflicts b) =
      (h.level == .pending || h.level == .exclusive) := by
  rcases h with _ | _ | _ | _ | ⟨_ | _⟩ <;> decide

theorem allLocks_in_window : ∀ l ∈ allLocks, l.file = .db ∧ pendingByte ≤ l.start ∧
    l.start + l.len ≤ pendingByte + 512 := by decide

theorem held_sub_allLocks (h : Hold) : ∀ l ∈ held h, l ∈ allLocks := by
  rcases h with _ | _ | _ | _ | ⟨_ | _⟩ <;> decide

theorem div_window {k o : Nat} (hk₁ : 9 ≤ k) (hk₂ : k ≤ 16) (h₁ : pendingByte ≤ o)
    (h₂ : o < pendingByte + 512) : o / 2 ^ k + 1 = lockBytePage (2 ^ k) := by
  have hp : pendingByte = 2 ^ k * 2 ^ (30 - k) := by
    rw [← Nat.pow_add, show k + (30 - k) = 30 by omega]; rfl
  have h512 : 512 ≤ 2 ^ k := by
    have : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk₁
    simpa using this
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have ho : o = (o - pendingByte) + 2 ^ k * 2 ^ (30 - k) := by omega
  unfold lockBytePage
  rw [ho, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), hp,
    Nat.mul_div_cancel_left _ hpos]
  simp

theorem shm_slots_distinct (a b : WalLock) (h : a.slot = b.slot) : a = b := by
  rcases a with _ | _ | _ | ⟨i⟩ <;> rcases b with _ | _ | _ | ⟨j⟩ <;>
    simp [WalLock.slot] at h ⊢ <;> first | omega | exact Fin.ext (by omega)

theorem shm_slot_lt (a : WalLock) : shmBase ≤ (a.byteLock .read).start ∧
    (a.byteLock .read).start < shmDms := by
  rcases a with _ | _ | _ | ⟨i⟩ <;> simp [WalLock.byteLock, WalLock.slot, shmBase, shmDms] <;> omega

theorem shm_db_disjoint (a : WalLock) (m : Mode) (h : Hold) :
    ∀ l ∈ held h, (a.byteLock m).conflicts l = false := by
  intro l hl
  have := (allLocks_in_window l (held_sub_allLocks h l hl)).1
  simp [ByteLock.conflicts, WalLock.byteLock, this]

theorem reachable_one_writer {ι : Type} [DecidableEq ι] {s : State ι} (h : Reachable s) {i j : ι}
    (hij : i ≠ j) (hi : 2 ≤ (s i).level.rank) : (s j).level.rank < 2 := by
  have := reachable_compatible h hij
  revert this hi
  cases (s i).level <;> cases (s j).level <;> decide

theorem reachable_exclusive_alone {ι : Type} [DecidableEq ι] {s : State ι} (h : Reachable s)
    {i j : ι} (hij : i ≠ j) (hi : (s i).level = .exclusive) : (s j).level = .none := by
  have := reachable_compatible h hij
  revert this
  rw [hi]
  cases (s j).level <;> decide

theorem shared_blocked_iff {ι : Type} [DecidableEq ι] (s : State ι) (i : ι) :
    (∀ j, j ≠ i → ∀ a ∈ [pendingRead, sharedRead], ∀ b ∈ held (s j), a.conflicts b = false) ↔
      ∀ j, j ≠ i → (s j).level ≠ .pending ∧ (s j).level ≠ .exclusive := by
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [← any_false, probe_blocked]
  cases (s j).level <;> simp

theorem held_in_lockBytePage (h : Hold) : ∀ l ∈ held h, l.file = .db ∧
    ∀ o, l.start ≤ o → o < l.start + l.len → ∀ k, 9 ≤ k → k ≤ 16 →
      o / 2 ^ k + 1 = lockBytePage (2 ^ k) := by
  intro l hl
  obtain ⟨hf, h₁, h₂⟩ := allLocks_in_window l (held_sub_allLocks h l hl)
  exact ⟨hf, fun o ho₁ ho₂ k hk₁ hk₂ => div_window hk₁ hk₂ (by omega) (by omega)⟩

end Silmaril.Proofs.Formats.Sqlite.Locking
