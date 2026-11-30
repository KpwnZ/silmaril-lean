module

public import Silmaril.Elf.LeafBundle.Canonical.Defs
import Silmaril.X86.PureLeaf.Canonical.Thms

public section

namespace Silmaril.Proofs.Elf.LeafBundle.Canonical

open Silmaril.Elf.LeafBundle
open Silmaril.Elf.LeafBundle.Canonical
open Silmaril.X86.PureLeaf (RegisterOp)
open Silmaril.X86.PureLeaf.Canonical

theorem validateReceipt_sound {artifact : Artifact} {row : RowDecl} {receipt : RowReceipt}
    {args : List Arg} {calls : List String} {body : Option (List RegisterOp)} {ir : Expr}
    {slice : Slice} (bound : receipt.slice = some slice)
    (h : validateReceipt artifact row receipt args calls body = .ok ir) :
    Correct slice.functionObject ir := by
  unfold validateReceipt at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rw [bound] at h
  change (if !slice.check artifact then .error .extent
    else if slice.hasRelocation then .error .relocations
    else (validate slice.functionObject args calls body).mapError ReceiptRejection.body) = .ok ir at h
  split at h
  · cases h
  split at h
  · cases h
  cases hv : validate slice.functionObject args calls body with
  | error e => simp [hv, Except.mapError] at h
  | ok result =>
    have he : result = ir := by simpa [hv, Except.mapError] using h
    rw [he] at hv
    exact validate_sound hv

end Silmaril.Proofs.Elf.LeafBundle.Canonical
