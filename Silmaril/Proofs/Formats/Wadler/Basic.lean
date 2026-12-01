module

public import Silmaril.Formats.Wadler.Defs

/-! # Proofs: exact measurement laws for the Wadler document renderer

The two induction proofs behind the measurement laws of
`Silmaril.Formats.Wadler.Doc` (`flatW` is an exact character count; `spaces n`
has length `n`). The short equational and equivalence laws are proved inline in
the `Thms` header. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Wadler

open Silmaril.Formats.Wadler

/-- `flatW` counts exactly the characters of the flat rendering. -/
theorem flatW_eq_length (d : Doc) : (Doc.flat d).length = Doc.flatW d := by
  induction d with
  | nil => rfl
  | text s => rfl
  | line => rfl
  | cat x y ihx ihy => simp [Doc.flat, Doc.flatW, String.length_append, ihx, ihy]
  | nest i x ih => simpa [Doc.flat, Doc.flatW] using ih
  | group x ih => simpa [Doc.flat, Doc.flatW] using ih

/-- `spaces n` is exactly `n` characters wide. -/
theorem spaces_length (n : Nat) : (Doc.spaces n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [Doc.spaces, String.length_append, ih, show " ".length = 1 from rfl]; omega

end Silmaril.Proofs.Formats.Wadler
