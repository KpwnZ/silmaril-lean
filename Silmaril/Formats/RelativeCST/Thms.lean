module

public import Silmaril.Formats.RelativeCST.Defs
public import Silmaril.Prelude.Span.Thms
import Silmaril.Proofs.Formats.RelativeCST.Coherence

public section

namespace Silmaril.Formats.RelativeCST

open Silmaril.Proofs.Formats.RelativeCST

variable {Ann : Type*} {Val : Type*}

/-- Erasing a supplied leaf produces a ref that round-trips through reconstruct. -/
theorem erase_supplied_ref {root abs : Span.Absolute} {val : Val}
    (h : abs.Within root) :
    ∃ rel : Span.Relative,
      RCST.erase root (.leaf (.supplied abs val) : RCST Ann Val) = some (.leaf (.ref rel)) ∧
      rel.reconstruct root = some abs :=
  Silmaril.Proofs.Formats.RelativeCST.erase_supplied_ref h

/-- Erase then reconstruct recovers the byte slice when the source is consistent. -/
theorem reconstruct_erase_supplied {root abs : Span.Absolute} {source : KBytes}
    {bytes : KBytes} {val : Val}
    (h_within : abs.Within root)
    (h_slice  : source.sliceSpan? abs = some bytes) :
    ∃ erased : RCST Ann Unit,
      RCST.erase root (.leaf (.supplied abs val) : RCST Ann Val) = some erased ∧
      RCST.reconstruct source root erased = some (.leaf (.supplied abs bytes)) :=
  Silmaril.Proofs.Formats.RelativeCST.reconstruct_erase_supplied h_within h_slice

/-- A node's annotation and span are preserved by erase. -/
theorem erase_node_shape {root : Span.Absolute} {ann : Ann} {span : Span.Absolute}
    {children : List (RCST Ann Val)} {erased : RCST Ann Unit}
    (h : RCST.erase root (.node ann span children) = some erased) :
    ∃ cs', erased = .node ann span cs' :=
  Silmaril.Proofs.Formats.RelativeCST.erase_node_shape h

/-- A ref leaf is a fixed point of erase. -/
@[simp] theorem erase_ref {root : Span.Absolute} {rel : Span.Relative} :
    RCST.erase root (.leaf (.ref rel) : RCST Ann Val) = some (.leaf (.ref rel)) :=
  Silmaril.Proofs.Formats.RelativeCST.erase_ref_self

end Silmaril.Formats.RelativeCST
