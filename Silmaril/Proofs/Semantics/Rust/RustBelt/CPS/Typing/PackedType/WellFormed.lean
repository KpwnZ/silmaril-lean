module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
open Iris Iris.Std Iris.BI Lifetime
open Borrow (LocalLifetimeIncl)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem external_entry (E : ExternalCtx) (α β : Lft) (h : (α, β) ∈ E) :
    externalCtx E ⊢ lft_incl (GF := GF) G.atomicName α β := by
  induction E with
  | nil => exact (List.not_mem_nil h).elim
  | cons entry rest ih =>
    obtain ⟨κ, κ'⟩ := entry
    change iprop(lifetimeIncl κ κ' ∗ externalCtx rest) ⊢ _
    iintro ⟨Hentry, Hrest⟩
    rcases List.mem_cons.mp h with he | ht
    · cases he
      have same : lifetimeIncl (GF := GF) α β = lft_incl G.atomicName α β := rfl
      isimp only [same] at Hentry
      iexact Hentry
    · iapply ih ht $$ Hrest

theorem ty_outlives_E_elctx_sat (E : ExternalCtx) (L : LocalCtx)
    (ty : PackedType GF) (wf : TyWf ty) (α β : Lft)
    (hsub : List.Subperm (ty_outlives_E wf β) E)
    (hincl : LocalLifetimeIncl (GF := GF) E L α β) :
    ExternalCtxSat (GF := GF) E L (ty_outlives_E wf α) := by
  have build (lfts : List Lft) (hmem : ∀ κ ∈ lfts, (β, κ) ∈ E) :
      ⊢ lft_incl G.atomicName α β -∗ externalCtx E -∗
        externalCtx (lfts.map (fun κ => (α, κ))) := by
    induction lfts with
    | nil =>
      have empty : externalCtx (GF := GF) ([] : ExternalCtx) = iprop(⌜True⌝) := rfl
      simp only [List.map_nil, empty]
      iintro _ _
      ipureintro
      trivial
    | cons κ rest ih =>
      have unfoldCons : externalCtx (GF := GF) ((α, κ) :: rest.map (fun k => (α, k))) =
          iprop(lft_incl G.atomicName α κ ∗ externalCtx (rest.map (fun k => (α, k)))) := rfl
      simp only [List.map_cons, unfoldCons]
      iintro #Hincl #HE
      isplitl []
      · have he := external_entry (GF := GF) E β κ (hmem κ (List.mem_cons_self ..))
        ihave #Hβκ := he $$ HE
        iapply lft_incl_trans G.atomicName α β κ $$ Hincl Hβκ
      · iapply ih (fun k hk => hmem k (List.mem_cons_of_mem κ hk)) $$ Hincl HE
  unfold ExternalCtxSat ty_outlives_E
  intro q
  iintro HL
  ihave #Hincl := hincl q $$ HL
  iintro !> #HE
  ihave #Hαβ := Hincl $$ HE
  iapply build wf.lfts (fun κ hk => hsub.subset (List.mem_map.mpr ⟨κ, hk, rfl⟩)) $$ Hαβ HE

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
