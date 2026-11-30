module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Subtype.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Inclusion.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Unique.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateSubtypeClient

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.AggregateSubtypeClient
open CPS.Typing.Shared.OwnedPointer
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem shorten_boxed_aggregate (ty : PackedType GF) (fresh : AtomicLft) :
    let child : Lft := {fresh}
    subtype [] [(child, [static])]
      (packedBox (packedSum (variants ty static))) (packedBox (packedSum (variants ty child))) := by
  let child : Lft := {fresh}
  let L : LocalCtx := [(child, [static])]
  have incl := lctx_lft_incl_local (GF := GF) [] L child static [static] List.mem_cons_self List.mem_cons_self
  have reference := shr_mono [] L static child ty ty incl (subtype_refl [] L ty)
  have component : subtype [] L (shortVariant ty static) (shortVariant ty child) :=
    product_mono' [] L _ _ (.cons (subtype_refl [] L _) (.cons (subtype_refl [] L _) (.cons reference .nil)))
  have sum : subtype [] L (packedSum (variants ty static)) (packedSum (variants ty child)) :=
    sum_mono' [] L _ _ (.cons component (.cons (subtype_refl [] L _) .nil))
  exact box_mono [] L _ _ sum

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
      [frame, .hasty p (packedBox (packedSum (variants ty static))).own] (aggregateCase p split whole)) := by
  let child : Lft := {fresh}
  let L : LocalCtx := [(child, [static])]
  let source := packedSum (variants ty static)
  let targetTypes := variants ty child
  let target := packedSum targetTypes
  let onSplit : ContCtxEntry GF := ⟨split, L, 0, fun _ =>
    ownedSumParts p target.size targetTypes (shortVariant ty child) [frame]⟩
  let onWhole : ContCtxEntry GF := ⟨whole, L, 0, fun _ => [.hasty p (packedBox target).own, frame]⟩
  let C := [onSplit, onWhole]
  let old := (packedBox source).own
  let new := (packedBox target).own
  have sub : subtype [] L (packedBox source) (packedBox target) := shorten_boxed_aggregate ty fresh
  have convert : OwnershipSubtype [] L old new 1 1 :=
    subtype_ownership [] L (packedBox source) (packedBox target) sub
  have take : TypeCtxExtractHasty [] L p new [frame, .hasty p old] [frame] :=
    tctx_extract_hasty_further [] L p new frame (tctx_extract_hasty_here [] L p p old new [] rfl convert)
  have typedSplit : ⊢ typedBody [] L C (ownedSumParts p target.size targetTypes (shortVariant ty child) [frame])
      (.app split.toExpr []) := typed_body_jump [] C onSplit #v[] List.mem_cons_self
  have typedWhole : ⊢ typedBody [] L C [.hasty p new, frame] (.app whole.toExpr []) :=
    typed_body_jump [] C onWhole #v[] (List.mem_cons_of_mem _ List.mem_cons_self)
  exact type_case_own [] L C _ [frame] p target.size targetTypes _ take
    (.cons (Or.inl typedSplit) (.cons (Or.inr typedWhole) .nil))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.AggregateSubtypeClient
