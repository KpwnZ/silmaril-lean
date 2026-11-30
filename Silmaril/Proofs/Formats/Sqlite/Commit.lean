module
public import Silmaril.Formats.Sqlite.Commit.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.Commit

open Silmaril.Formats.Sqlite.Commit

variable {ι : Type} [DecidableEq ι]

theorem set_self {α : Type} (f : ι → α) (i : ι) (a : α) : upd f i a i = a := by simp [upd]
theorem set_ne {α : Type} (f : ι → α) {i j : ι} (a : α) (h : j ≠ i) : upd f i a j = f j := by
  simp [upd, h]

/-! ## Super-journal: all or nothing -/

/-- Before the commit point every participant recovers `old`; after it,
`new`. Non-participants are never touched. -/
def SInv (p : ι → Bool) (s : RState ι) : Prop :=
  ((s.phase ≠ .committed ∧ (s.phase = .linking → s.super = true) ∧
      ∀ i, p i = true → (s.journal i = .absent → s.db i = .old) ∧
        (s.journal i = .linked → s.super = true)) ∨
    (s.phase = .committed ∧ s.super = false ∧
      ∀ i, p i = true → s.db i = .new ∧ s.journal i ≠ .hot)) ∧
  ∀ i, p i = false → s.db i = .old ∧ s.journal i = .absent

omit [DecidableEq ι] in
theorem sinv_init (p : ι → Bool) : SInv p RState.init :=
  ⟨.inl ⟨by simp [RState.init], by simp [RState.init], fun _ _ => by simp [RState.init]⟩,
    fun _ _ => by simp [RState.init]⟩

theorem sinv_step {p : ι → Bool} {s t : RState ι} (hs : SInv p s) (st : SuperStep p s t) :
    SInv p t := by
  obtain ⟨hmain, hout⟩ := hs
  cases st with
  | openJournal i hp hph hj =>
    rcases hmain with ⟨hne, hl, hall⟩ | ⟨hc, -, -⟩
    · refine ⟨.inl ⟨hne, hl, fun k hk => ?_⟩, fun k hk => ?_⟩
      · by_cases e : k = i
        · subst e; simp [set_self]
        · simpa [set_ne _ _ e] using hall k hk
      · have e : k ≠ i := fun e => by subst e; simp_all
        simpa [set_ne _ _ e] using hout k hk
    · simp_all
  | writeDb i img hp hph hj himg =>
    rcases hmain with ⟨hne, hl, hall⟩ | ⟨hc, -, -⟩
    · refine ⟨.inl ⟨hne, hl, fun k hk => ?_⟩, fun k hk => ?_⟩
      · by_cases e : k = i
        · subst e; exact ⟨fun h => absurd h hj, (hall k hk).2⟩
        · simpa [set_ne _ _ e] using hall k hk
      · have e : k ≠ i := fun e => by subst e; simp_all
        simpa [set_ne _ _ e] using hout k hk
    · exact absurd hc hph
  | createSuper hph =>
    rcases hmain with ⟨hne, hl, hall⟩ | ⟨hc, -, -⟩
    · exact ⟨.inl ⟨by simp, by simp, fun k hk => ⟨(hall k hk).1, by simp⟩⟩, hout⟩
    · simp_all
  | link i hp hph hj =>
    rcases hmain with ⟨hne, hl, hall⟩ | ⟨hc, -, -⟩
    · refine ⟨.inl ⟨hne, hl, fun k hk => ?_⟩, fun k hk => ?_⟩
      · by_cases e : k = i
        · subst e; simp [set_self, hl hph]
        · simpa [set_ne _ _ e] using hall k hk
      · have e : k ≠ i := fun e => by subst e; simp_all
        simpa [set_ne _ _ e] using hout k hk
    · simp_all
  | commit hph hall' =>
    refine ⟨.inr ⟨rfl, rfl, fun k hk => ?_⟩, hout⟩
    obtain ⟨hj, hd⟩ := hall' k hk
    simp [hj, hd]
  | finish i hp hph =>
    rcases hmain with ⟨hne, -, -⟩ | ⟨hc, hsup, hall⟩
    · exact absurd hph hne
    · refine ⟨.inr ⟨hc, hsup, fun k hk => ?_⟩, fun k hk => ?_⟩
      · by_cases e : k = i
        · subst e; simp [set_self, (hall k hk).1]
        · simpa [set_ne _ _ e] using hall k hk
      · have e : k ≠ i := fun e => by subst e; simp_all
        simpa [set_ne _ _ e] using hout k hk

theorem sinv_reachable {p : ι → Bool} {s : RState ι} (h : SuperReachable p s) : SInv p s := by
  induction h with
  | init => exact sinv_init p
  | step _ st ih => exact sinv_step ih st

theorem super_atomic {p : ι → Bool} {s : RState ι} (h : SuperReachable p s) :
    (∀ i, p i = true → s.recover i = .old) ∨ (∀ i, p i = true → s.recover i = .new) := by
  obtain ⟨hmain, -⟩ := sinv_reachable h
  rcases hmain with ⟨-, -, hall⟩ | ⟨-, hsup, hall⟩
  · refine .inl fun i hi => ?_
    obtain ⟨ha, hl⟩ := hall i hi
    unfold RState.recover
    cases hj : s.journal i <;> simp_all
  · refine .inr fun i hi => ?_
    obtain ⟨hd, hh⟩ := hall i hi
    unfold RState.recover
    cases hj : s.journal i <;> simp_all

theorem super_outside {p : ι → Bool} {s : RState ι} (h : SuperReachable p s) (i : ι)
    (hi : p i = false) : s.recover i = .old := by
  obtain ⟨hd, hj⟩ := (sinv_reachable h).2 i hi
  simp [RState.recover, hd, hj]

/-! ## Each file on its own -/

def FInv (p : ι → Bool) (s : FState ι) : Prop :=
  ∀ i, (s.done i = false ∧ (s.journal i = .absent → s.db i = .old) ∧ s.journal i ≠ .linked ∧
      (p i = false → s.journal i = .absent)) ∨
    (s.done i = true ∧ s.db i = .new ∧ s.journal i = .absent)

theorem finv_step {p : ι → Bool} {s t : FState ι} (hs : FInv p s) (st : FileStep p s t) :
    FInv p t := by
  cases st with
  | openJournal i hp hd hj =>
    intro k
    by_cases e : k = i
    · subst e; exact .inl ⟨hd, by simp [set_self], by simp [set_self], by simp [hp]⟩
    · simpa [set_ne _ _ e] using hs k
  | writeDb i img hp hd hj himg =>
    intro k
    by_cases e : k = i
    · subst e
      exact .inl ⟨hd, by simp [hj], by simp [hj], by simp [hp]⟩
    · simpa [set_ne _ _ e] using hs k
  | commit i hp hd hj hdb =>
    intro k
    by_cases e : k = i
    · subst e; exact .inr ⟨by simp [set_self], hdb, by simp [set_self]⟩
    · simpa [set_ne _ _ e] using hs k

theorem finv_reachable {p : ι → Bool} {s : FState ι} (h : FileReachable p s) : FInv p s := by
  induction h with
  | init => intro i; exact .inl ⟨rfl, fun _ => rfl, by simp [FState.init], fun _ => rfl⟩
  | step _ st ih => exact finv_step ih st

theorem file_atomic {p : ι → Bool} {s : FState ι} (h : FileReachable p s) (i : ι) :
    s.recover i = .old ∨ s.recover i = .new := by
  rcases finv_reachable h i with ⟨-, ha, -, -⟩ | ⟨-, hd, hj⟩
  · unfold FState.recover; cases hj : s.journal i <;> simp_all
  · simp [FState.recover, hj, hd]

theorem file_mixed {p : ι → Bool} {i j : ι} (hij : i ≠ j) (hi : p i = true) :
    ∃ s, FileReachable p s ∧ s.recover i = .new ∧ s.recover j = .old := by
  let s₁ : FState ι := { FState.init with journal := upd FState.init.journal i .hot }
  let s₂ : FState ι := { s₁ with db := upd s₁.db i .new }
  let s₃ : FState ι :=
    { s₂ with journal := upd s₂.journal i .absent, done := upd s₂.done i true }
  have r₁ : FileReachable p s₁ := .step .init (.openJournal _ i hi rfl rfl)
  have r₂ : FileReachable p s₂ :=
    .step r₁ (.writeDb _ i .new hi rfl (by simp [s₁, set_self]) (by decide))
  have r₃ : FileReachable p s₃ :=
    .step r₂ (.commit _ i hi rfl (by simp [s₂, s₁, set_self]) (by simp [s₂, set_self]))
  refine ⟨s₃, r₃, ?_, ?_⟩
  · simp [s₃, s₂, s₁, FState.recover, set_self]
  · simp [s₃, s₂, s₁, FState.recover, set_ne _ _ (Ne.symm hij), FState.init]

/-- Deleting a hot journal while the database is torn leaves it torn. -/
theorem journal_needed {p : ι → Bool} {i : ι} (hi : p i = true) :
    ∃ s, FileReachable p s ∧ s.recover i = .old ∧
      ({ s with journal := upd s.journal i .absent } : FState ι).recover i = .torn := by
  let s₁ : FState ι := { FState.init with journal := upd FState.init.journal i .hot }
  let s₂ : FState ι := { s₁ with db := upd s₁.db i .torn }
  have r₁ : FileReachable p s₁ := .step .init (.openJournal _ i hi rfl rfl)
  have r₂ : FileReachable p s₂ :=
    .step r₁ (.writeDb _ i .torn hi rfl (by simp [s₁, set_self]) (by decide))
  exact ⟨s₂, r₂, by simp [s₂, s₁, FState.recover, set_self],
    by simp [s₂, s₁, FState.recover, set_self]⟩

/-! ## WAL -/

def WInv (p : ι → Bool) (s : WState ι) : Prop :=
  ∀ i, (s.db i = .old ∧ s.wal i ≠ .committed ∧ (p i = false → s.wal i = .empty)) ∨
    s.wal i = .committed ∨ (s.db i = .new ∧ s.wal i = .empty)

theorem winv_step {p : ι → Bool} {s t : WState ι} (hs : WInv p s) (st : WalStep p s t) :
    WInv p t := by
  cases st with
  | append i hp hdb hw =>
    intro k
    by_cases e : k = i
    · subst e; exact .inl ⟨hdb, by simp [set_self], by simp [hp]⟩
    · simpa [set_ne _ _ e] using hs k
  | commit i hp hw =>
    intro k
    by_cases e : k = i
    · subst e; exact .inr (.inl (by simp [set_self]))
    · simpa [set_ne _ _ e] using hs k
  | checkpoint i img hp hw himg =>
    intro k
    by_cases e : k = i
    · subst e; exact .inr (.inl hw)
    · simpa [set_ne _ _ e] using hs k
  | reset i hp hw hdb =>
    intro k
    by_cases e : k = i
    · subst e; exact .inr (.inr ⟨hdb, by simp [set_self]⟩)
    · simpa [set_ne _ _ e] using hs k
  | shm i v => exact hs

theorem winv_reachable {p : ι → Bool} {s : WState ι} (h : WalReachable p s) : WInv p s := by
  induction h with
  | init => intro i; exact .inl ⟨rfl, by simp [WState.init], fun _ => rfl⟩
  | step _ st ih => exact winv_step ih st

theorem wal_atomic {p : ι → Bool} {s : WState ι} (h : WalReachable p s) (i : ι) :
    s.recover i = .old ∨ s.recover i = .new := by
  rcases winv_reachable h i with ⟨hd, hw, -⟩ | hw | ⟨hd, hw⟩
  · unfold WState.recover; cases e : s.wal i <;> simp_all
  · simp [WState.recover, hw]
  · simp [WState.recover, hw, hd]

theorem wal_mixed {p : ι → Bool} {i j : ι} (hij : i ≠ j) (hi : p i = true) :
    ∃ s, WalReachable p s ∧ s.recover i = .new ∧ s.recover j = .old := by
  let s₁ : WState ι := { WState.init with wal := upd WState.init.wal i .frames }
  let s₂ : WState ι := { s₁ with wal := upd s₁.wal i .committed }
  have r₁ : WalReachable p s₁ := .step .init (.append _ i hi rfl rfl)
  have r₂ : WalReachable p s₂ := .step r₁ (.commit _ i hi (by simp [s₁, set_self]))
  refine ⟨s₂, r₂, ?_, ?_⟩
  · simp [s₂, WState.recover, set_self]
  · simp [s₂, s₁, WState.recover, set_ne _ _ (Ne.symm hij), WState.init]

/-- Losing `-wal` after a commit but before a complete checkpoint loses the
transaction or leaves a torn database. -/
theorem wal_needed {p : ι → Bool} {i : ι} (hi : p i = true) :
    ∃ s, WalReachable p s ∧ s.recover i = .new ∧
      ({ s with wal := upd s.wal i .empty } : WState ι).recover i = .torn := by
  let s₁ : WState ι := { WState.init with wal := upd WState.init.wal i .frames }
  let s₂ : WState ι := { s₁ with wal := upd s₁.wal i .committed }
  let s₃ : WState ι := { s₂ with db := upd s₂.db i .torn }
  have r₁ : WalReachable p s₁ := .step .init (.append _ i hi rfl rfl)
  have r₂ : WalReachable p s₂ := .step r₁ (.commit _ i hi (by simp [s₁, set_self]))
  have r₃ : WalReachable p s₃ :=
    .step r₂ (.checkpoint _ i .torn hi (by simp [s₂, set_self]) (by decide))
  exact ⟨s₃, r₃, by simp [s₃, s₂, WState.recover, set_self],
    by simp [s₃, s₂, WState.recover, set_self]⟩

/-! ## Selection -/

omit [DecidableEq ι] in
theorem nTrans_eq_zero_of_wal {ws : List Writer} (h : ∀ w ∈ ws, w.mode = .wal) : nTrans ws = 0 := by
  unfold nTrans
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro w hw
  simp [h w hw, JournalMode.superCandidate]

theorem nTrans_le_length (ws : List Writer) : nTrans ws ≤ ws.length :=
  List.length_filter_le _ _

end Silmaril.Proofs.Formats.Sqlite.Commit
