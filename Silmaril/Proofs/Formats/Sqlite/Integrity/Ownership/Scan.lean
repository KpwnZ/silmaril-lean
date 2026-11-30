module
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs
import Mathlib.Data.List.Nodup

/-! The scan's diagnostics, each characterized by the claims; hence the scan
is clean exactly when ownership is `Exact`. -/
public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Ownership

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity.Ownership

/-- The lock-byte page is never a pointer-map page (`ptrmapPageno` skips it). -/
theorem lockPage_not_pointerMap (frame : Frame) : frame.pointerMap frame.lockPage = false := by
  simp only [Frame.pointerMap, Frame.lockPage, File.Header.isPointerMapPage, File.pointerMapPage]
  have : 1 ≤ frame.header.lockPage := by simp [File.Header.lockPage]
  split
  · simp; omega
  · split <;> simp_all

theorem has_set (marks : Marks) (page other : Nat) (inside : page < marks.size) :
    Marks.has (marks.setIfInBounds page true) other = (other == page || Marks.has marks other) := by
  simp only [Marks.has, Array.getElem?_setIfInBounds]
  by_cases h : page = other
  · subst h; simp [inside]
  · have : (other == page) = false := by simp; omega
    simp [h, this]

theorem has_initialMarks (frame : Frame) (page : Nat) :
    (initialMarks frame).has page = true ↔ frame.InBounds page ∧ page = frame.lockPage := by
  have one : 1 ≤ frame.lockPage := by simp [Frame.lockPage, File.Header.lockPage]
  simp only [initialMarks, Marks.has, Array.getElem?_setIfInBounds,
    Array.size_replicate, Array.getElem?_replicate, Frame.InBounds]
  by_cases h : frame.lockPage = page
  · subst h; by_cases lt : frame.lockPage < frame.pageCount + 1 <;> simp [lt] <;> omega
  · have : page ≠ frame.lockPage := fun e => h e.symm
    simp only [h, ↓reduceIte, this, and_false, iff_false]
    split <;> simp

/-- The diagnostics `checkRef` has emitted after visiting `seen`. -/
def Emitted (frame : Frame) (seen : List Nat) : Diagnostic → Prop
  | .invalidPage page => page ∈ seen ∧ (page = 0 ∨ frame.pageCount < page)
  | .secondReference page => frame.InBounds page ∧
      (2 ≤ seen.count page ∨ (page = frame.lockPage ∧ 1 ≤ seen.count page))
  | _ => False

/-- The state after visiting `seen`. -/
structure Inv (frame : Frame) (seen : List Nat) (state : Marks × List Diagnostic) : Prop where
  size : state.1.size = frame.pageCount + 1
  marks : ∀ page, state.1.has page = true ↔
    frame.InBounds page ∧ (page = frame.lockPage ∨ page ∈ seen)
  out : ∀ d, d ∈ state.2 ↔ Emitted frame seen d

theorem inv_initial (frame : Frame) : Inv frame [] (initialMarks frame, []) where
  size := by simp [initialMarks]
  marks page := by simpa using has_initialMarks frame page
  out d := by cases d <;> simp [Emitted]

theorem inv_visit (frame : Frame) (seen : List Nat) (state : Marks × List Diagnostic)
    (x : Nat) (inv : Inv frame seen state) : Inv frame (seen ++ [x]) (visit frame state x) := by
  obtain ⟨marks, out⟩ := state
  obtain ⟨size, hmarks, hout⟩ := inv
  simp only at size hmarks hout
  unfold visit
  by_cases oob : x = 0 ∨ frame.pageCount < x
  · simp only [oob, ↓reduceIte]
    refine ⟨size, fun page => ?_, fun d => ?_⟩
    · rw [hmarks]; simp only [Frame.InBounds, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨b, h⟩; exact ⟨b, h.elim Or.inl (Or.inr ∘ Or.inl)⟩
      · rintro ⟨b, h | h | h⟩
        · exact ⟨b, Or.inl h⟩
        · exact ⟨b, Or.inr h⟩
        · subst h; omega
    · simp only [List.mem_cons, hout]
      cases d with
      | invalidPage p =>
        simp only [Emitted, Diagnostic.invalidPage.injEq, List.mem_append, List.mem_singleton]
        constructor
        · rintro (rfl | ⟨m, o⟩)
          · exact ⟨Or.inr rfl, oob⟩
          · exact ⟨Or.inl m, o⟩
        · rintro ⟨m | rfl, o⟩
          · exact Or.inr ⟨m, o⟩
          · exact Or.inl rfl
      | secondReference p =>
        simp only [Emitted, reduceCtorEq, false_or, List.count_append, List.count_singleton]
        constructor
        · rintro ⟨b, h⟩
          have : (x == p) = false := by simp [Frame.InBounds] at b ⊢; omega
          simp only [this]; exact ⟨b, h⟩
        · rintro ⟨b, h⟩
          have : (x == p) = false := by simp [Frame.InBounds] at b ⊢; omega
          simp only [this] at h; exact ⟨b, h⟩
      | neverUsed p => simp [Emitted]
      | pointerMapReferenced p => simp [Emitted]
  · have inb : frame.InBounds x := by simp [Frame.InBounds] at oob ⊢; omega
    simp only [oob, ↓reduceIte]
    by_cases marked : marks.has x = true
    · simp only [marked, ↓reduceIte]
      have prior := (hmarks x).mp marked
      refine ⟨size, fun page => ?_, fun d => ?_⟩
      · rw [hmarks]; simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨b, h⟩; exact ⟨b, h.elim Or.inl (Or.inr ∘ Or.inl)⟩
        · rintro ⟨b, h | h | rfl⟩
          · exact ⟨b, Or.inl h⟩
          · exact ⟨b, Or.inr h⟩
          · exact prior
      · simp only [List.mem_cons, hout]
        cases d with
        | invalidPage p =>
          simp only [Emitted, reduceCtorEq, false_or, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨m, o⟩; exact ⟨Or.inl m, o⟩
          · rintro ⟨m | rfl, o⟩
            · exact ⟨m, o⟩
            · exact absurd o oob
        | secondReference p =>
          simp only [Emitted, Diagnostic.secondReference.injEq, List.count_append,
            List.count_singleton]
          by_cases e : p = x
          · subst e
            have : 1 ≤ seen.count p ∨ p = frame.lockPage := by
              rcases prior.2 with h | h
              · exact Or.inr h
              · exact Or.inl (List.count_pos_iff.mpr h)
            simp only [beq_self_eq_true, ↓reduceIte, true_or, true_iff]
            exact ⟨inb, by omega⟩
          · have : (x == p) = false := by simp; omega
            simp [this, e]
        | neverUsed p => simp [Emitted]
        | pointerMapReferenced p => simp [Emitted]
    · have notMarked : marks.has x = false := by simpa using marked
      simp only [notMarked, Bool.false_eq_true, ↓reduceIte]
      have fresh : x ≠ frame.lockPage ∧ x ∉ seen := by
        have := (hmarks x).not.mp marked
        exact ⟨fun h => this ⟨inb, Or.inl h⟩, fun h => this ⟨inb, Or.inr h⟩⟩
      have inside : x < marks.size := by simp [Frame.InBounds] at inb; omega
      refine ⟨by simp [size], fun page => ?_, fun d => ?_⟩
      · rw [has_set marks x page inside, Bool.or_eq_true, hmarks, beq_iff_eq]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (rfl | ⟨b, h⟩)
          · exact ⟨inb, Or.inr (Or.inr rfl)⟩
          · exact ⟨b, h.elim Or.inl (Or.inr ∘ Or.inl)⟩
        · rintro ⟨b, h | h | rfl⟩
          · exact Or.inr ⟨b, Or.inl h⟩
          · exact Or.inr ⟨b, Or.inr h⟩
          · exact Or.inl rfl
      · simp only [hout]
        cases d with
        | invalidPage p =>
          simp only [Emitted, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨m, o⟩; exact ⟨Or.inl m, o⟩
          · rintro ⟨m | rfl, o⟩
            · exact ⟨m, o⟩
            · exact absurd o oob
        | secondReference p =>
          simp only [Emitted, List.count_append, List.count_singleton]
          by_cases e : p = x
          · subst e
            have zero : seen.count p = 0 := List.count_eq_zero.mpr fresh.2
            simp [zero, fresh.1]
          · have : (x == p) = false := by simp; omega
            simp [this]
        | neverUsed p => simp [Emitted]
        | pointerMapReferenced p => simp [Emitted]

theorem inv_foldl (frame : Frame) :
    ∀ (xs seen : List Nat) (state : Marks × List Diagnostic), Inv frame seen state →
      Inv frame (seen ++ xs) (xs.foldl (visit frame) state)
  | [], seen, state, inv => by simpa using inv
  | x :: xs, seen, state, inv => by
    have := inv_foldl frame xs (seen ++ [x]) _ (inv_visit frame seen state x inv)
    simpa using this

theorem inv_pages (frame : Frame) (claims : Claims) :
    Inv frame claims.pages (claims.pages.foldl (visit frame) (initialMarks frame, [])) := by
  simpa using inv_foldl frame claims.pages [] _ (inv_initial frame)

theorem mem_sweep (frame : Frame) (marks : Marks) (d : Diagnostic) :
    d ∈ sweep frame marks ↔ match d with
      | .neverUsed page => frame.InBounds page ∧ marks.has page = false ∧
          frame.pointerMap page = false
      | .pointerMapReferenced page => frame.InBounds page ∧ marks.has page = true ∧
          frame.pointerMap page = true
      | _ => False := by
  simp only [sweep, List.mem_flatMap, List.mem_range'_1, List.mem_append]
  cases d with
  | invalidPage p => simp
  | secondReference p => simp
  | neverUsed p =>
    simp only [Frame.InBounds]
    constructor
    · rintro ⟨q, ⟨lo, hi⟩, h | h⟩
      · split at h <;> simp_all; omega
      · split at h <;> simp_all
    · rintro ⟨⟨lo, hi⟩, m, pm⟩
      exact ⟨p, ⟨lo, by omega⟩, Or.inl (by simp [m, pm])⟩
  | pointerMapReferenced p =>
    simp only [Frame.InBounds]
    constructor
    · rintro ⟨q, ⟨lo, hi⟩, h | h⟩
      · split at h <;> simp_all
      · split at h <;> simp_all; omega
    · rintro ⟨⟨lo, hi⟩, m, pm⟩
      exact ⟨p, ⟨lo, by omega⟩, Or.inr (by simp [m, pm])⟩

theorem mem_scan (frame : Frame) (claims : Claims) (d : Diagnostic) :
    d ∈ scan frame claims ↔ match d with
      | .invalidPage page => page ∈ claims.pages ∧ (page = 0 ∨ frame.pageCount < page)
      | .secondReference page => frame.InBounds page ∧
          (2 ≤ claims.pages.count page ∨ (page = frame.lockPage ∧ page ∈ claims.pages))
      | .neverUsed page => frame.InBounds page ∧ ¬ frame.Reserved page ∧ page ∉ claims.pages
      | .pointerMapReferenced page => frame.InBounds page ∧ frame.pointerMap page = true ∧
          page ∈ claims.pages := by
  have inv := inv_pages frame claims
  simp only [scan, List.mem_append, List.mem_reverse, inv.out, mem_sweep]
  have lock := lockPage_not_pointerMap frame
  cases d with
  | invalidPage p => simp [Emitted]
  | secondReference p =>
    simp only [Emitted, or_false, Nat.one_le_iff_ne_zero, ne_eq,
      List.count_eq_zero, not_not]
  | neverUsed p =>
    simp only [Emitted, false_or, Frame.Reserved]
    constructor
    · rintro ⟨b, m, pm⟩
      have := (inv.marks p).not.mp (by simp [m])
      refine ⟨b, ?_, fun h => this ⟨b, Or.inr h⟩⟩
      rintro (h | h)
      · exact this ⟨b, Or.inl h⟩
      · simp [pm] at h
    · rintro ⟨b, r, n⟩
      refine ⟨b, ?_, by simpa using fun h => r (Or.inr h)⟩
      have : ¬ (frame.InBounds p ∧ (p = frame.lockPage ∨ p ∈ claims.pages)) := by
        rintro ⟨_, h | h⟩
        · exact r (Or.inl h)
        · exact n h
      simpa using (inv.marks p).not.mpr this
  | pointerMapReferenced p =>
    simp only [Emitted, false_or]
    constructor
    · rintro ⟨b, m, pm⟩
      rcases ((inv.marks p).mp m).2 with h | h
      · subst h; simp [lock] at pm
      · exact ⟨b, pm, h⟩
    · rintro ⟨b, pm, h⟩
      exact ⟨b, (inv.marks p).mpr ⟨b, Or.inr h⟩, pm⟩

theorem scan_eq_nil_iff (frame : Frame) (claims : Claims) :
    scan frame claims = [] ↔ Exact frame claims := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro none
    have h := fun d => (mem_scan frame claims d).not.mp (none d)
    have bounds : ∀ page ∈ claims.pages, frame.InBounds page := by
      intro p m
      have := h (.invalidPage p)
      simp only [not_and, not_or, not_lt] at this
      have := this m; simp [Frame.InBounds]; omega
    refine ⟨bounds, ?_, ?_, ?_⟩
    · rw [List.nodup_iff_count_le_one]
      intro p
      by_cases m : p ∈ claims.pages
      · have := h (.secondReference p)
        simp only [not_and, not_or] at this
        have := (this (bounds p m)).1; omega
      · simp [List.count_eq_zero.mpr m]
    · intro p m r
      rcases r with r | r
      · have := h (.secondReference p)
        simp only [not_and, not_or] at this
        exact (this (bounds p m)).2 r m
      · have := h (.pointerMapReferenced p)
        simp only [not_and] at this
        exact this (bounds p m) r m
    · intro p b r
      have := h (.neverUsed p)
      simp only [not_and, not_not] at this
      exact this b r
  · intro exact d
    rw [mem_scan]
    cases d with
    | invalidPage p =>
      rintro ⟨m, o⟩
      have := exact.inBounds p m; simp [Frame.InBounds] at this; omega
    | secondReference p =>
      rintro ⟨_, h | ⟨rfl, m⟩⟩
      · have := List.nodup_iff_count_le_one.mp exact.exclusive p; omega
      · exact exact.unreserved _ m (Or.inl rfl)
    | neverUsed p => rintro ⟨b, r, n⟩; exact n (exact.complete p b r)
    | pointerMapReferenced p => rintro ⟨_, pm, m⟩; exact exact.unreserved p m (Or.inr pm)

end Silmaril.Proofs.Formats.Sqlite.Integrity.Ownership
