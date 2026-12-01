module

public import Silmaril.Formats.Footprint.Defs

public section

namespace Silmaril.Proofs.Formats.Footprint

open Silmaril.Formats.Footprint

variable {FileId : Type*} [DecidableEq FileId]

theorem partial_ne_complete : Coverage.partial ≠ Coverage.complete := by
  intro h; exact nomatch h

theorem safeHull_partial (fp : Footprint FileId) (h : fp.coverage = .partial) :
    fp.safeHull = none := by
  simp [Footprint.safeHull, h]

theorem safeHull_empty : (Footprint.empty : Footprint FileId).safeHull = none := by
  simp [Footprint.safeHull, Footprint.empty, FileSpan.hull]

theorem safeHull_singleton (s : FileSpan.FileSpan FileId) :
    (Footprint.singleton s).safeHull =
      some ⟨s.file, ⟨s.span.start, s.span.stop - s.span.start⟩⟩ := by
  simp [Footprint.safeHull, Footprint.singleton, FileSpan.hull,
        Nat.min_self, Nat.max_self]

theorem exactlyCovered_empty : (Footprint.empty : Footprint FileId).ExactlyCovered := by
  simp [Footprint.ExactlyCovered, Footprint.safeHull, Footprint.empty]

theorem exactlyCovered_singleton (s : FileSpan.FileSpan FileId) :
    (Footprint.singleton s).ExactlyCovered := by
  simp [Footprint.ExactlyCovered, safeHull_singleton, Footprint.singleton]
  intro pos h1 h2
  exact ⟨s, List.mem_cons_self _ _, h1, h2⟩

end Silmaril.Proofs.Formats.Footprint
