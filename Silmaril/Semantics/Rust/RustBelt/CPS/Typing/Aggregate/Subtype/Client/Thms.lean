module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Subtype.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateSubtypeClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.AggregateSubtypeClient

open Iris Iris.BI Lifetime Packed Shared.OwnedPointer

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Compose the existing shared-reference shortening rule with product, sum,
and box subtyping. The result gives both ownership and sharing transport. -/
theorem shorten_boxed_aggregate (ty : PackedType GF) (fresh : AtomicLft) :
    let child : Lft := {fresh}
    subtype [] [(child, [static])]
      (packedBox (packedSum (variants ty static))) (packedBox (packedSum (variants ty child))) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateSubtypeClient.shorten_boxed_aggregate ty fresh

/-- Transport the owned box, read its tag and pass the shorter variant's
product together with its tag and padding to the selected continuation. -/
theorem shorten_aggregate_and_case (ty : PackedType GF) (fresh : AtomicLft) (p : Expr)
    (split whole : Value) (frame : TypeCtxEntry GF) :
    let child : Lft := {fresh}
    let L := [(child, [static])]
    let targetTypes := variants ty child
    let target := packedSum targetTypes
    let onSplit : ContCtxEntry GF := ⟨split, L, 0, fun _ =>
      ownedSumParts p target.size targetTypes (shortVariant ty child) [frame]⟩
    let onWhole : ContCtxEntry GF := ⟨whole, L, 0, fun _ =>
      [.hasty p (packedBox target).own, frame]⟩
    (⊢ typedBody [] L [onSplit, onWhole]
      [frame, .hasty p (packedBox (packedSum (variants ty static))).own] (aggregateCase p split whole)) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateSubtypeClient.shorten_aggregate_and_case ty fresh p split whole frame

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.AggregateSubtypeClient
