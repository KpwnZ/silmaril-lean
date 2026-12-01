module

public import Silmaril.Formats.RelativeCST.Defs
public import Silmaril.Prelude.Span.Thms

public section

namespace Silmaril.Proofs.Formats.RelativeCST

open Silmaril.Formats.RelativeCST
open Silmaril.Span

variable {Ann : Type*} {Val : Type*}

/-- Erasing a supplied leaf produces a ref whose relative span reconstructs
to the original absolute span. -/
theorem erase_supplied_ref {root abs : Span.Absolute} {val : Val}
    (h : abs.Within root) :
    ∃ rel : Span.Relative,
      RCST.erase root (.leaf (.supplied abs val) : RCST Ann Val) = some (.leaf (.ref rel)) ∧
      rel.reconstruct root = some abs := by
  -- erase returns Some exactly when Within holds
  obtain ⟨rel, h_rel⟩ : ∃ rel, Span.Relative.erase root abs = some rel := by
    exact ⟨_, by simp [Span.Relative.erase, h]⟩
  refine ⟨rel, ?_, ?_⟩
  · simp [RCST.erase, h_rel]
  · -- reconstruct_erase: (erase root abs).bind (·.reconstruct root) = some abs
    have key := Silmaril.Span.Relative.reconstruct_erase h
    rw [h_rel, Option.bind] at key
    exact key

/-- Erase then reconstruct recovers the byte slice when the source is consistent. -/
theorem reconstruct_erase_supplied {root abs : Span.Absolute} {source : KBytes}
    {bytes : KBytes} {val : Val}
    (h_within : abs.Within root)
    (h_slice  : source.sliceSpan? abs = some bytes) :
    ∃ erased : RCST Ann Unit,
      RCST.erase root (.leaf (.supplied abs val) : RCST Ann Val) = some erased ∧
      RCST.reconstruct source root erased = some (.leaf (.supplied abs bytes)) := by
  obtain ⟨rel, h_erase, h_rel⟩ := erase_supplied_ref h_within (Ann := Ann) (Val := Val)
  refine ⟨.leaf (.ref rel), h_erase, ?_⟩
  simp [RCST.reconstruct, h_rel, h_slice]

/-- `erase` is shape-preserving: a node stays a node with the same annotation and span. -/
theorem erase_node_shape {root : Span.Absolute} {ann : Ann} {span : Span.Absolute}
    {children : List (RCST Ann Val)} {erased : RCST Ann Unit}
    (h : RCST.erase root (.node ann span children) = some erased) :
    ∃ cs', erased = .node ann span cs' := by
  simp only [RCST.erase] at h
  match hlist : RCST.eraseList root children with
  | none     => simp [hlist] at h
  | some cs' => simp [hlist] at h; exact ⟨cs', h.symm⟩

/-- A ref leaf is a fixed point of erase. -/
theorem erase_ref_self {root : Span.Absolute} {rel : Span.Relative} :
    RCST.erase root (.leaf (.ref rel) : RCST Ann Val) = some (.leaf (.ref rel)) := rfl

end Silmaril.Proofs.Formats.RelativeCST
