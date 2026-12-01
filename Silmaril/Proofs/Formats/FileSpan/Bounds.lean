module

public import Silmaril.Formats.FileSpan.Defs

public section

namespace Silmaril.Proofs.Formats.FileSpan

open Silmaril.Formats.FileSpan

variable {FileId : Type*} [DecidableEq FileId]

theorem hull_nil : hull ([] : List (Silmaril.Formats.FileSpan.FileSpan FileId)) = none := rfl

theorem hull_singleton (s : Silmaril.Formats.FileSpan.FileSpan FileId) :
    hull [s] = some ⟨s.file, ⟨s.span.start, s.span.stop - s.span.start⟩⟩ := by
  simp [hull, Nat.min_self, Nat.max_self]

theorem overlaps_comm {a b : Silmaril.Formats.FileSpan.FileSpan FileId} :
    a.Overlaps b ↔ b.Overlaps a := by
  simp only [FileSpan.Overlaps, FileSpan.SameFile, eq_comm]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

theorem within_refl (a : Silmaril.Formats.FileSpan.FileSpan FileId) : a.Within a :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem within_trans {a b c : Silmaril.Formats.FileSpan.FileSpan FileId}
    (hab : a.Within b) (hbc : b.Within c) : a.Within c :=
  ⟨hab.1.trans hbc.1, Nat.le_trans hbc.2.1 hab.2.1, Nat.le_trans hab.2.2 hbc.2.2⟩

/-- An empty span does not overlap any span. -/
theorem empty_not_overlaps (file : FileId) (pos : Nat)
    (b : Silmaril.Formats.FileSpan.FileSpan FileId) :
    ¬ (FileSpan.empty file pos).Overlaps b := by
  simp [FileSpan.Overlaps, FileSpan.empty, Span.Absolute.stop]
  omega

/-- Adjacent spans in the same file do not overlap. -/
theorem adjacent_not_overlaps {a b : Silmaril.Formats.FileSpan.FileSpan FileId}
    (hadj : a.Adjacent b) : ¬ a.Overlaps b := by
  obtain ⟨_, hadj⟩ := hadj
  intro ⟨_, h1, h2⟩
  rcases hadj with h | h <;> simp [Span.Absolute.stop] at h <;> omega

end Silmaril.Proofs.Formats.FileSpan
