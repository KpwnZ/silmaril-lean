module

public import Silmaril.Prelude.Span.KTokens.Defs
import Silmaril.Prelude.Span.ExtentShape.Thms
import Silmaril.Prelude.Tokens.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Prelude.Span.KTokens

open Silmaril Silmaril.KTokens Silmaril.ChunkSeq.Balanced

universe u
variable {τ : Type u}

theorem slice_eq_some_iff {source result : KTokens τ} {span : Span.Absolute} :
    source.sliceSpan? span = some result ↔
      span.Fits source.size ∧ result = source.slice span.start span.length := by
  unfold sliceSpan?
  split <;> simp_all [eq_comm]

/-- A successful slice produces the matching sublist of the source's tokens. -/
theorem slice_spec {source result : KTokens τ} {span : Span.Absolute}
    (h : source.sliceSpan? span = some result) :
    result.size = span.length ∧
      result.toList = (source.toList.drop span.start).take span.length := by
  obtain ⟨fits, rfl⟩ := slice_eq_some_iff.mp h
  simp only [Span.Absolute.Fits, Span.Absolute.stop] at fits
  exact ⟨by rw [size_slice]; omega, toList_slice ..⟩

/-- The shape observed from a `KTokens` tree equals the canonical left-packed extent shape
for the same token count. The observation satisfies the seam from `ExtentShape.Thms`. -/
theorem shape_eq_canonical (tokens : KTokens τ) :
    observeShape tokens.val = Span.ExtentShape.canonical .left tokens.size :=
  have h := Span.ExtentShape.canonical_of_balanced_seq tokens observeShape
    (observeEmpty := rfl) (observeNode := fun _ _ _ _ => rfl)
  by simpa [Span.ExtentShape.orient] using h

end Silmaril.Proofs.Prelude.Span.KTokens
