module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.GetMut.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Cell.Common
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Borrow CPS.Typing.Shared.UniqueRef Cell
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (larger := scope) (by simp)

private theorem fixed_value (v : Value) (x : String) (arg : Expr) :
    v.toExpr.subst x arg = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

attribute [local simp] closed_value_at fixed_value
  cellGetMutCleanup cellGetMutWrite cellGetMutAfterCall deleteExpr endLifetimeExpr
  Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed Expr.substBinder Expr.subst Expr.substEach
  Binder.names Binder.name? List.filterMap

private noncomputable abbrev cellOwn : Ownership GF := packedBox (cellType boolPacked)

private noncomputable abbrev cellEntry (c : Location) : TypeCtxEntry GF :=
  .hasty (.lit (.loc c)) cellOwn

private noncomputable abbrev cellBlocked (c : Location) (α : Lft) : TypeCtxEntry GF :=
  .blocked (.lit (.loc c)) α cellOwn

private noncomputable abbrev getMutSig : Lft → FunctionParams GF 1 :=
  cellGetMutParams boolPacked ⟨[], []⟩

private noncomputable abbrev getMutFn : TypeCtxEntry GF :=
  .hasty cellGetMut.toExpr (functionOwnership getMutSig)

private noncomputable abbrev clientRet (c : Location) (k : Value) (frame : TypeCtxEntry GF) : ContCtxEntry GF :=
  ⟨k, [], 0, fun _ => [cellEntry c, frame]⟩

private theorem end_after_write (α : Lft) (c : Location) (k : Value) (frame : TypeCtxEntry GF) :
    ⊢ typedBody [] [(α, [])] [clientRet c k frame] [cellBlocked c α, frame]
      (.letIn .anon endLifetimeExpr (.app k.toExpr [])) := by
  let ret := clientRet c k frame
  let tail := Expr.app k.toExpr []
  have closed : tail.Closed [] := by simp [tail]
  have unblocks : UnblockTctx α [cellBlocked c α, frame] [cellEntry c, frame] :=
    unblock_tctx_cons_unblock α _ _ (tail := unblock_tctx_cons α frame)
  iapply type_endlft [] [] [ret] _ _ α [] tail closed unblocks
  exact typed_body_jump [] [ret] ret #v[] List.mem_cons_self

private theorem wp_store_true_then (L : LocalCtx) (tid : NaInvPoolName) (α : Lft) (ptr : Value)
    (alive : LocalLifetimeAlive (GF := GF) [] L α) (tail : Expr) (closed : tail.Closed []) :
    ⊢ lftCtx -∗ externalCtx [] -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      uniqOwnership α boolOwnership tid [ptr] -∗
      (NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ WP tail {{ _v, True }}) -∗
      WP (Expr.letIn .anon (Expr.write .na1 ptr.toExpr (.lit (.int 1))) tail) {{ _v, True }} := by
  iintro #HLft #HE Hpool HL Huniq Hnext
  iapply wp_spawn_let .anon _ tail closed
  have sized : OwnershipHasSize (boolOwnership (GF := GF)) 1 := owned_size boolPacked
  ihave Hwrite := type_assign_uniq_instr [] L α boolOwnership sized alive ptr (.lit (.int 1))
  iunfold typedInstruction at Hwrite
  ihave Hwrite := Hwrite $$ %tid HLft HE Hpool HL [Huniq]
  · iunfold typeCtx
    isplitl [Huniq]
    · have eval : evalPath ptr.toExpr = some ptr := by cases ptr <;> exact toValue_toExpr _
      iapply (tctx_hasty_val' tid ptr.toExpr ptr (uniqOwnership α boolOwnership) eval).mpr $$ Huniq
    · iapply (type_ctx_value tid (.lit (.int 1)) boolOwnership).mpr
      iunfold boolOwnership
      ipureintro
      exact Or.inr rfl
  have rhs : (Value.lit (.int 1)).toExpr = Expr.lit (.int 1) := rfl
  isimp only [rhs] at Hwrite
  iapply wp_wand $$ Hwrite
  iintro %_ ⟨Hpool, HL, _⟩
  inext
  iunfold Expr.substBinder
  iapply Hnext $$ Hpool HL

private theorem after_get_mut (α : Lft) (c : Location) (k r : Value) (frame : TypeCtxEntry GF) :
    ⊢ typedBody [] [(α, [])] [clientRet c k frame]
      [.hasty r.toExpr (packedBox (packedUniqueRef α boolPacked)), getMutFn,
        cellBlocked c α, frame]
      (cellGetMutAfterCall k.toExpr r.toExpr) := by
  let L : LocalCtx := [(α, [])]
  let ref := packedUniqueRef α (boolPacked (GF := GF))
  let tail := cellGetMutWrite k.toExpr r.toExpr (.var "ptr")
  have closed : tail.Closed ["ptr"] := by simp [tail]
  iunfold typedBody
  iintro %tid #HLft #HE Hpool HL Hcont Hinput
  have split : typeCtx tid [.hasty r.toExpr (packedBox ref), getMutFn, cellBlocked c α, frame] ⊢
      typeCtx tid [.hasty r.toExpr (packedBox ref)] ∗ typeCtx tid [getMutFn, cellBlocked c α, frame] :=
    (type_ctx_append tid [_] _).mp
  icases split $$ Hinput with ⟨Hr, Hrest⟩
  isimp only [typeCtx] at Hrest
  icases Hrest with ⟨_, Hblocked, Hframe, _⟩
  ihave Hbox := (type_ctx_value tid r (packedBox ref)).mp $$ Hr
  have shape : packedBox ref = boxOwnership 1 (uniqOwnership α boolOwnership) := rfl
  have sized : OwnershipHasSize (uniqOwnership α (boolOwnership (GF := GF))) 1 := owned_size ref
  isimp only [shape] at Hbox
  iunfold cellGetMutAfterCall
  iapply wp_load_single_box_then (uniqOwnership α boolOwnership) sized tid r "ptr" tail closed
    (fun _ => iprop(True)) $$ Hbox [Hpool HL Hcont Hblocked Hframe]
  iintro %v Huniq Hbox
  let cleanup := cellGetMutCleanup k.toExpr r.toExpr
  have cleanupClosed : cleanup.Closed [] := by simp [cleanup]
  have substituted : tail.subst "ptr" v.toExpr =
      .letIn .anon (.write .na1 v.toExpr (.lit (.int 1))) cleanup := by simp [tail, cleanup]
  isimp only [substituted]
  have alive : LocalLifetimeAlive (GF := GF) [] L α :=
    lctx_lft_alive_local [] L α [] (by simp [L]) (by simp)
  iapply wp_store_true_then L tid α v alive cleanup cleanupClosed $$
    HLft HE Hpool HL Huniq [Hbox Hcont Hblocked Hframe]
  iintro Hpool HL
  let finish := Expr.letIn .anon endLifetimeExpr (.app k.toExpr [])
  have finishClosed : finish.Closed [] := by simp [finish]
  have code : cleanup = .letIn .anon (deleteExpr 1 r.toExpr) finish := rfl
  isimp only [code]
  iapply wp_delete_then [] L tid 1 (uninitOwnership 1) (uninit_ownership_has_size 1)
    r finish finishClosed (fun _ => iprop(True)) $$ HLft HE Hpool HL Hbox [Hcont Hblocked Hframe]
  iintro Hpool HL
  ihave Hend := end_after_write α c k frame
  iunfold typedBody at Hend
  iapply Hend $$ %tid HLft HE Hpool HL Hcont [Hblocked Hframe]
  isimp only [typeCtx]
  iframe Hblocked Hframe

private theorem get_mut_external_sat (α κ : Lft) :
    ExternalCtxSat (GF := GF) (callExternal [] [α] κ) [(α, [])] ((getMutSig (GF := GF) α).external κ) := by
  have call : callExternal [] [α] κ = [(κ, α)] := rfl
  have param : (getMutSig (GF := GF) α).external κ = [(κ, α), (κ, α)] := rfl
  have target : externalCtx (GF := GF) [(κ, α), (κ, α)] =
      iprop(lifetimeIncl κ α ∗ lifetimeIncl κ α ∗ True) := rfl
  rw [call, param]
  intro q
  rw [target]
  iunfold externalCtx
  iintro _ !> ⟨#Hincl, _⟩
  iframe Hincl

private theorem type_get_mut_write_end (α : Lft) (c b : Location) (k : Value)
    (frame : TypeCtxEntry GF) :
    ⊢ typedBody [] [(α, [])] [clientRet c k frame]
      [getMutFn, .hasty (.lit (.loc b)) (packedBox (packedUniqueRef α (cellType boolPacked))),
        cellBlocked c α, frame]
      (cellGetMutWriteEnd k.toExpr (.lit (.loc b))) := by
  let L : LocalCtx := [(α, [])]
  let arg := Expr.lit (.loc b)
  let input : TypeCtxEntry GF := .hasty arg (packedBox (packedUniqueRef α (cellType boolPacked)))
  let rest : TypeCtx GF := [getMutFn, cellBlocked c α, frame]
  let body := cellGetMutAfterCall k.toExpr (.var "result")
  have closed : body.Closed ["result"] := by simp [body]
  have argsClosed : ∀ a ∈ [arg], a.Closed [] := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    rfl
  have alive : ∀ κ ∈ L.map Prod.fst, LocalLifetimeAlive (GF := GF) [] L κ := by
    intro κ mem
    have same : κ = α := by simpa [L] using mem
    subst κ
    exact lctx_lft_alive_local [] L α [] (by simp [L]) (by simp)
  have extract : TypeCtxExtractCtx [] L (callPathInputs (getMutSig α) [arg])
      [getMutFn, input, cellBlocked c α, frame] rest :=
    tctx_extract_ctx_perm [] L (List.Perm.swap input getMutFn [cellBlocked c α, frame])
  have rule := type_letcall α [] L [clientRet c k frame] _ rest cellGetMut.toExpr [arg]
    getMutSig (.named "result") body closed cellGetMut.closed argsClosed List.mem_cons_self
    alive (get_mut_external_sat α) extract
  iunfold cellGetMutWriteEnd
  iapply rule
  iintro %r
  have substituted : Expr.substBinder (.named "result") r.toExpr body =
      cellGetMutAfterCall k.toExpr r.toExpr := by
    simp [body]
  isimp only [substituted]
  exact after_get_mut α c k r frame

theorem wp_cell_get_mut_write_end (tid : NaInvPoolName) (c b : Location) (k : Value)
    (frame : TypeCtxEntry GF) :
    ⊢ lftCtx -∗ NonAtomicInvariant.own tid ⊤ -∗ packedBox (cellType boolPacked) tid [.lit (.loc c)] -∗
      ▷ mapstoVec b 1 [.lit (.loc c)] -∗ ▷ freeable b 1 1 -∗ typeCtxEntry tid frame -∗
      (NonAtomicInvariant.own tid ⊤ -∗ ▷ ownedCells c boolPacked.own tid -∗ ▷ freeable c 1 1 -∗
        typeCtxEntry tid frame -∗ WP (Expr.app k.toExpr []) {{ _v, True }}) -∗
      WP (cellGetMutWriteEnd k.toExpr (.lit (.loc b))) {{ _v, True }} := by
  iintro #HLft Hpool Howner Hcells Hfree Hframe Hk
  iapply fupd_wp
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ CoPset.subseteq_top $$
    Hctx with ⟨%a, Htok, #Hend⟩
  let α : Lft := {a}
  let cVal : Value := .lit (.loc c)
  let bVal : Value := .lit (.loc b)
  let own := (cellType (boolPacked (GF := GF))).own
  let ref := packedUniqueRef α (cellType (boolPacked (GF := GF)))
  have borrow := tctx_borrow (GF := GF) [] [] (.lit (.loc c)) 1 1 own α tid 1
  rw [own_ptr_box] at borrow
  imod borrow $$ HLft [] [] [Howner] with ⟨_, Hborrowed⟩
  · iunfold externalCtx
    itrivial
  · iunfold localCtxAt
    itrivial
  · have asEntry : cellOwn tid [cVal] ⊢ typeCtx tid [.hasty (.lit (.loc c)) (boxOwnership 1 own)] :=
      (type_ctx_value tid cVal cellOwn).mpr
    iapply asEntry $$ Howner
  isimp only [typeCtx] at Hborrowed
  icases Hborrowed with ⟨Huniq, Hblocked, _⟩
  have inputShape : typeCtxEntry tid (.hasty (.lit (.loc c)) (uniqOwnership α own)) ⊢ ref.own tid [cVal] :=
    (tctx_hasty_val' tid (.lit (.loc c)) cVal ref.own rfl).mp
  ihave Huniq := inputShape $$ Huniq
  have blockedShape : TypeCtxEntry.blocked (.lit (.loc c)) α (boxOwnership 1 own) =
      cellBlocked c α := rfl
  isimp only [blockedShape] at Hblocked
  imodintro
  ihave Hrun := type_get_mut_write_end α c b k frame
  iunfold typedBody at Hrun
  iapply Hrun $$ %tid HLft [] Hpool [Htok] [Hk] [Huniq Hcells Hfree Hblocked Hframe]
  · iunfold externalCtx
    itrivial
  · iunfold localCtx, localLifetime
    isplitl [Htok]
    · iexists α
      iframe Htok Hend
      ipureintro
      simp only [List.foldr_nil, lft_intersect, static, disjUnion_empty_left]
    · iunfold localCtx
      itrivial
  · iunfold contCtx
    iintro %entry %mem
    have same : entry = clientRet c k frame := List.mem_singleton.mp mem
    subst entry
    iunfold contCtxEntry
    iintro %args Hpool _ HT
    have empty : args.toList.map Value.toExpr = [] := by
      rw [List.length_eq_zero_iff.mp (by simp : args.toList.length = 0)]
      rfl
    isimp only [typeCtx] at HT
    isimp only [empty]
    icases HT with ⟨Howner, Hframe, _⟩
    let cVal : Value := .lit (.loc c)
    have recover := (tctx_hasty_val' (GF := GF) tid (.lit (.loc c)) cVal cellOwn rfl).mp
    ihave Howner := recover $$ Howner
    have ownership : cellOwn (GF := GF) tid [cVal] =
        iprop((▷ ownedCells c boolPacked.own tid) ∗ ▷ freeable c 1 1) := rfl
    isimp only [ownership] at Howner
    icases Howner with ⟨Hpayload, Hfree⟩
    iapply Hk $$ Hpool Hpayload Hfree Hframe
  · isimp only [typeCtx]
    isplitl []
    · iapply (tctx_hasty_val' tid cellGetMut.toExpr cellGetMut
        (functionOwnership getMutSig) rfl).mpr
      iapply cell_get_mut_own boolPacked ⟨[], []⟩ tid
    isplitl [Huniq Hcells Hfree]
    · have input : packedBox ref tid [bVal] ⊢
          typeCtxEntry tid (.hasty (.lit (.loc b)) (packedBox ref)) :=
        (tctx_hasty_val' tid (.lit (.loc b)) bVal (packedBox ref) rfl).mpr
      iapply input
      have shape : packedBox ref = boxOwnership 1 ref.own := rfl
      isimp only [shape, bVal, boxOwnership]
      isplitr [Hfree]
      · inext
        iexists [cVal]
        iframe Hcells Huniq
      · iexact Hfree
    iframe Hblocked Hframe

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
