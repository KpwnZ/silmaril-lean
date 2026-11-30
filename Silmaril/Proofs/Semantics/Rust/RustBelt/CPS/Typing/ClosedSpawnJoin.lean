module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.ClosedMain.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.IntegerWorker.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedSpawn.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.TypedJoin.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.ClosedSpawnJoin CPS.Typing.Packed
open Iris Iris.BI Iris.ProgramLogic Iris.Std Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF] [TokenG GF]
local bi (IProp GF)

private theorem closed_value_at (v : Value) (scope : List String) :
    v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (by simp)

private theorem fixed_value (v : Value) (x : String) (arg : Expr) :
    v.toExpr.subst x arg = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

attribute [local simp] closed_value_at fixed_value
  spawnJoinMainBody initializeEnv spawnCall joinCall deleteResult returnUnit letCall letCallInvoke
  newExpr deleteExpr endLifetimeExpr Expr.letCont Expr.letIn Expr.Closed Expr.isClosed Expr.areClosed
  Expr.substBinder Expr.subst Expr.substEach Binder.names Binder.name? List.filterMap

private noncomputable abbrev returnContext (κ : Lft) (k : Value) : ContCtx GF :=
  [returnCont κ k (boxOwnership 0 unitOwnership)]

private noncomputable abbrev spawnParams : Unit → FunctionParams GF 1 :=
  fun _ => spawnFunctionParams spawnInteger spawnInteger spawnIntegerWf spawnIntegerWf

private noncomputable abbrev joinParams : Unit → FunctionParams GF 1 :=
  fun _ => joinFunctionParams spawnInteger spawnIntegerWf

private abbrev spawnValue : Value := spawnLibraryFn intCallOnce

private noncomputable abbrev libraryCtx : TypeCtx GF :=
  [.hasty spawnValue.toExpr (functionOwnership spawnParams),
    .hasty joinBoxFn.toExpr (functionOwnership joinParams)]

omit [TokenG GF] in
private theorem return_new_unit (κ : Lft) (k : Value) (T : TypeCtx GF) :
    ⊢ typedBody [] [(κ, [])] (returnContext κ k) T (returnUnit k.toExpr) := by
  let e := Expr.app k.toExpr [.var "unit"]
  have closed : e.Closed (Binder.names [.named "unit"]) := by simp [e]
  have code : returnUnit k.toExpr = .letIn (.named "unit") (newExpr 0) e := rfl
  rw [code]
  iapply type_new [] [(κ, [])] (returnContext κ k) T (.named "unit") 0 e closed (by decide)
  iintro %v
  have reduce : Expr.substBinder (.named "unit") v.toExpr e = .app k.toExpr [v.toExpr] := by simp [e]
  have zero : (0 : Int).toNat = 0 := rfl
  isimp only [reduce, zero]
  iunfold typedBody
  iintro %tid _ _ Hpool HL HC HT
  let head : TypeCtxEntry GF := .hasty v.toExpr (boxOwnership 0 (uninitOwnership 0))
  have split : typeCtx tid (head :: T) ⊣⊢ iprop(typeCtx tid [head] ∗ typeCtx tid T) :=
    type_ctx_append tid [head] T
  icases split.mp $$ HT with ⟨Hbox, _⟩
  ihave Hbox := (type_ctx_value tid v (boxOwnership 0 (uninitOwnership 0))).mp $$ Hbox
  cases v
  case' lit literal => cases literal
  case lit.loc l =>
    let v : Value := .lit (.loc l)
    let entry := returnCont (GF := GF) κ k (boxOwnership 0 unitOwnership)
    have mem : entry ∈ returnContext (GF := GF) κ k := List.mem_cons_self
    iunfold contCtx at HC
    ihave Hk := HC $$ %entry %mem
    iunfold contCtxEntry at Hk
    isimp only [entry, returnCont] at Hk
    let args := Vector.singleton v
    ihave Hk := Hk $$ %args Hpool HL
    have code : args.toList.map Value.toExpr = [v.toExpr] := rfl
    have input : args[0].toExpr = v.toExpr := rfl
    isimp only [code, input] at Hk
    have addr : v.toExpr = .lit (.loc l) := rfl
    isimp only [addr] at Hk
    isimp only [show (Value.lit (.loc l)).toExpr = Expr.lit (.loc l) from rfl]
    iapply Hk
    have boxed := (type_ctx_value tid v (boxOwnership (GF := GF) 0 unitOwnership)).mpr
    rw [addr] at boxed
    iapply boxed
    iapply (box_unit_ownership tid v).mpr
    iunfold boxUnitOwn
    ipureintro
    exact ⟨l, rfl⟩
  all_goals
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟩

omit [TokenG GF] in
private theorem local_alive (κ : Lft) :
    ∀ a ∈ ([(κ, [])] : LocalCtx).map Prod.fst, LocalLifetimeAlive (GF := GF) [] [(κ, [])] a := by
  intro a mem
  have eq : a = κ := List.mem_singleton.mp mem
  subst a
  exact lctx_lft_alive_local [] _ κ [] (by simp) (by simp)

omit [TokenG GF] in
private theorem empty_external_sat (κ fresh : Lft) :
    ExternalCtxSat (GF := GF) (callExternal [] [κ] fresh) [(κ, [])] [] := by
  intro q
  iintro _ !> _
  iunfold externalCtx
  itrivial

private theorem type_join (κ : Lft) (k handle : Value) :
    ⊢ typedBody [] [(κ, [])] (returnContext κ k)
      (.hasty handle.toExpr (packedBox (joinHandleType spawnInteger)) :: libraryCtx)
      (joinCall handle.toExpr k.toExpr) := by
  let L : LocalCtx := [(κ, [])]
  let entry := TypeCtxEntry.hasty handle.toExpr (packedBox (joinHandleType (spawnInteger (GF := GF))))
  let e := deleteResult (.var "result") k.toExpr
  have closed : e.Closed (Binder.names [.named "result"]) := by simp [e]
  have env (fresh : Lft) : ExternalCtxSat (GF := GF) (callExternal [] (L.map Prod.fst) fresh) L
      ((joinParams (GF := GF) ()).external fresh) := empty_external_sat κ fresh
  have input : callPathInputs (joinParams (GF := GF) ()) [handle.toExpr] = [entry] := rfl
  have extract : TypeCtxExtractCtx [] L (callPathInputs (joinParams (GF := GF) ()) [handle.toExpr])
      (entry :: libraryCtx) libraryCtx := by rw [input]; exact tctx_extract_ctx_perm [] L (.refl _)
  have closedArgs : ∀ a ∈ [handle.toExpr], a.Closed [] := by
    intro a mem
    rw [List.mem_singleton.mp mem]
    exact handle.closed
  have rule := type_letcall () [] L (returnContext κ k) (entry :: libraryCtx) libraryCtx
    joinBoxFn.toExpr [handle.toExpr] joinParams (.named "result") e closed joinBoxFn.closed closedArgs
    (by simp [libraryCtx]) (local_alive κ) env extract
  have code : letCall joinBoxFn.toExpr [handle.toExpr] (.named "result") e =
      joinCall handle.toExpr k.toExpr := rfl
  rw [code] at rule
  iapply rule
  iintro %r
  have subst : Expr.substBinder (.named "result") r.toExpr e = deleteResult r.toExpr k.toExpr := by simp [e]
  have ty : (joinParams (GF := GF) ()).result = spawnInteger := rfl
  isimp only [subst, ty]
  have tailClosed : (returnUnit k.toExpr).Closed [] := by simp
  have delete := type_delete [] L (returnContext κ k)
    (.hasty r.toExpr (packedBox spawnInteger) :: libraryCtx) libraryCtx
    1 (spawnInteger (GF := GF)).own (owned_size spawnInteger)
    r.toExpr (returnUnit k.toExpr) tailClosed (.refl _)
  have code : Expr.letIn .anon (deleteExpr (↑(1 : Nat)) r.toExpr) (returnUnit k.toExpr) =
      deleteResult r.toExpr k.toExpr := rfl
  rw [code] at delete
  iapply delete
  exact return_new_unit κ k libraryCtx

private theorem type_spawn (κ : Lft) (k arg : Value) :
    ⊢ typedBody [] [(κ, [])] (returnContext κ k)
      (.hasty arg.toExpr (packedBox spawnInteger) :: libraryCtx)
      (spawnCall arg.toExpr k.toExpr) := by
  let L : LocalCtx := [(κ, [])]
  let entry := TypeCtxEntry.hasty arg.toExpr (packedBox (spawnInteger (GF := GF)))
  let e := joinCall (.var "handle") k.toExpr
  have closed : e.Closed (Binder.names [.named "handle"]) := by simp [e]
  have env (fresh : Lft) : ExternalCtxSat (GF := GF) (callExternal [] (L.map Prod.fst) fresh) L
      ((spawnParams (GF := GF) ()).external fresh) := empty_external_sat κ fresh
  have input : callPathInputs (spawnParams (GF := GF) ()) [arg.toExpr] = [entry] := rfl
  have extract : TypeCtxExtractCtx [] L (callPathInputs (spawnParams (GF := GF) ()) [arg.toExpr])
      (entry :: libraryCtx) libraryCtx := by rw [input]; exact tctx_extract_ctx_perm [] L (.refl _)
  have closedArgs : ∀ a ∈ [arg.toExpr], a.Closed [] := by
    intro a mem
    rw [List.mem_singleton.mp mem]
    exact arg.closed
  have rule := type_letcall () [] L (returnContext κ k) (entry :: libraryCtx) libraryCtx
    spawnValue.toExpr [arg.toExpr] spawnParams (.named "handle") e closed spawnValue.closed closedArgs
    (by simp [libraryCtx]) (local_alive κ) env extract
  have code : letCall spawnValue.toExpr [arg.toExpr] (.named "handle") e =
      spawnCall arg.toExpr k.toExpr := rfl
  rw [code] at rule
  iapply rule
  iintro %h
  have subst : Expr.substBinder (.named "handle") h.toExpr e = joinCall h.toExpr k.toExpr := by simp [e]
  isimp only [subst]
  exact type_join κ k h

private theorem type_spawn_with_box (κ : Lft) (k arg : Value) :
    ⊢ typedBody [] [(κ, [])] (returnContext κ k) [.hasty arg.toExpr (packedBox spawnInteger)]
      (spawnCall arg.toExpr k.toExpr) := by
  let ty := spawnInteger (GF := GF)
  let wf := spawnIntegerWf (GF := GF)
  have sp : TypedVal spawnValue (functionOwnership (spawnParams (GF := GF))) :=
    spawn_type ty ty wf wf spawn_integer_send spawn_integer_send intCallOnce int_call_once_typed
  have jn : TypedVal joinBoxFn (functionOwnership (joinParams (GF := GF))) := join_type ty wf
  iunfold typedBody
  iintro %tid #HLft #HE Hpool HL HC Harg
  iapply fupd_wp
  ihave Hsp := sp [] [(κ, [])]
  iunfold typedInstruction at Hsp
  imod (wp_value_fupd (show Language.IntoVal spawnValue.toExpr spawnValue from ⟨rfl⟩)).mp $$
    (Hsp $$ %tid HLft HE Hpool HL []) with ⟨Hpool, HL, Hsp⟩
  · iunfold typeCtx
    itrivial
  ihave Hjn := jn [] [(κ, [])]
  iunfold typedInstruction at Hjn
  imod (wp_value_fupd (show Language.IntoVal joinBoxFn.toExpr joinBoxFn from ⟨rfl⟩)).mp $$
    (Hjn $$ %tid HLft HE Hpool HL []) with ⟨Hpool, HL, Hjn⟩
  · iunfold typeCtx
    itrivial
  imodintro
  ihave Hrun := type_spawn κ k arg
  iunfold typedBody at Hrun
  iapply Hrun $$ %tid HLft HE Hpool HL HC [Harg Hsp Hjn]
  have frameArg : typeCtx tid (.hasty arg.toExpr (packedBox spawnInteger) :: libraryCtx) ⊣⊢
      iprop(typeCtx tid [.hasty arg.toExpr (packedBox spawnInteger)] ∗ typeCtx tid libraryCtx) :=
    type_ctx_append tid [.hasty arg.toExpr (packedBox spawnInteger)] libraryCtx
  iapply frameArg.mpr
  iframe Harg
  have frameFn : typeCtx tid libraryCtx ⊣⊢ iprop(
      typeCtx tid [.hasty spawnValue.toExpr (functionOwnership spawnParams)] ∗
      typeCtx tid [.hasty joinBoxFn.toExpr (functionOwnership joinParams)]) :=
    type_ctx_append tid [.hasty spawnValue.toExpr (functionOwnership spawnParams)]
      [.hasty joinBoxFn.toExpr (functionOwnership joinParams)]
  iapply frameFn.mpr
  iframe Hsp Hjn

omit [TokenG GF] in
private theorem initialize_int (E : ExternalCtx) (L : LocalCtx) (p : Value) :
    ⊢ typedInstruction E L
      [.hasty p.toExpr (boxOwnership 1 (uninitOwnership 1))] (.write .na1 p.toExpr (.lit (.int 37)))
      (fun _ => [.hasty p.toExpr (packedBox spawnInteger)]) := by
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL HT
  icases (type_ctx_value tid p (boxOwnership 1 (uninitOwnership 1))).mp $$ HT with Hbox
  cases p
  case' lit literal => cases literal
  case lit.loc l =>
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨Hcells, Hfree⟩
    icases Hcells with ⟨%vs, Hcells, Hsize⟩
    iunfold uninitOwnership at Hsize
    iapply fupd_wp
    imod Hsize with %len
    obtain ⟨old, rfl⟩ := List.length_eq_one_iff.mp len
    iunfold mapstoVec at Hcells
    icases Hcells with ⟨Hold, _⟩
    imodintro
    isimp only [show (Value.lit (.loc l)).toExpr = Expr.lit (.loc l) from rfl]
    ihave Hwrite := wp_write_na (GF := GF) ⊤ l old
      (show (Expr.lit (.int 37)).toValue = some (.lit (.int 37)) from rfl) $$ Hold
    iapply wp_wand $$ Hwrite
    iintro %_ ⟨_, Hcell⟩
    iframe Hpool HL
    let p : Value := .lit (.loc l)
    have shape : packedBox (spawnInteger (GF := GF)) tid [p] = boxOwnership 1 integerOwnership tid [p] := rfl
    have addr : p.toExpr = .lit (.loc l) := rfl
    have boxed := (type_ctx_value tid p (packedBox (spawnInteger (GF := GF)))).mpr
    have boxLoc : boxOwnership 1 (integerOwnership (GF := GF)) tid [p] =
        iprop((▷ ∃ vs, mapstoVec l 1 vs ∗ integerOwnership tid vs) ∗ ▷ freeable l 1 1) := rfl
    rw [addr, shape, boxLoc] at boxed
    iapply boxed
    isplitr [Hfree]
    · inext
      iexists [.lit (.int 37)]
      isimp only [mapstoVec, integerOwnership]
      iframe Hcell
      ipureintro
      exact ⟨37, rfl⟩
    · have freeLoc : (match (1 : Nat) with
        | 0 => iprop(True)
        | n + 1 => freeable (GF := GF) l 1 (n + 1)) = freeable (GF := GF) l 1 1 := rfl
      isimp only [freeLoc] at Hfree
      iexact Hfree
  all_goals
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟩

private theorem type_main_body (κ : Lft) (k : Value) :
    ⊢ typedBody [] [(κ, [])] (returnContext κ k) [] (spawnJoinMainBody k.toExpr) := by
  let L : LocalCtx := [(κ, [])]
  let e := initializeEnv (.var "env") k.toExpr
  have closed : e.Closed (Binder.names [.named "env"]) := by simp [e]
  have code : spawnJoinMainBody k.toExpr = .letIn (.named "env") (newExpr 1) e := rfl
  rw [code]
  iapply type_new [] L (returnContext κ k) [] (.named "env") 1 e closed (by decide)
  iintro %arg
  have subst : Expr.substBinder (.named "env") arg.toExpr e = initializeEnv arg.toExpr k.toExpr := by simp [e]
  have one : (1 : Int).toNat = 1 := rfl
  isimp only [subst, one]
  let T : TypeCtx GF := [.hasty arg.toExpr (boxOwnership 1 (uninitOwnership 1))]
  let U : TypeCtx GF := [.hasty arg.toExpr (packedBox spawnInteger)]
  have closedTail : (spawnCall arg.toExpr k.toExpr).Closed [] := by simp
  have run := type_seq [] L (returnContext κ k) T [] T U
    (.write .na1 arg.toExpr (.lit (.int 37))) (spawnCall arg.toExpr k.toExpr) closedTail
    (initialize_int [] L arg) (tctx_extract_ctx_perm [] L (.refl _))
  have expr : Expr.letIn .anon (.write .na1 arg.toExpr (.lit (.int 37))) (spawnCall arg.toExpr k.toExpr) =
      initializeEnv arg.toExpr k.toExpr := rfl
  rw [expr] at run
  iapply run
  exact type_spawn_with_box κ k arg

theorem closed_spawn_join_main_typed :
    TypedVal (GF := GF) closedSpawnJoinMain mainType := by
  apply typed_val_nullary
  intro _ κ k
  have subst : unaryBody .anon (.named "return") (spawnJoinMainBody (.var "return")) k =
      spawnJoinMainBody k.toExpr := by simp [unaryBody]
  rw [subst]
  exact type_main_body κ k

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
