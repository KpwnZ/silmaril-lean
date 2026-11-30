module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Boxed.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Iris.Std Iris.ProgramLogic
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF] [TokenG GF]
local bi (IProp GF)

omit [TokenG GF] in
theorem wp_spawn_let (binder : Binder) (left body : Expr)
    (closed : body.Closed (Binder.names [.anon, binder])) (post : Value → IProp GF) :
    (WP left {{ v, ▷ WP (Expr.substBinder binder v.toExpr body) {{ post }} }}) ⊢
      WP (Expr.letIn binder left body) {{ post }} := by
  let next : Value := .recursive .anon [binder] body closed
  have bind :
      WP left {{ v, WP (Expr.app next.toExpr [v.toExpr]) {{ post }} }} ⊢
        WP (Expr.letIn binder left body) {{ post }} :=
    wp_bind (EvContext.fill ([.appR next [] []] : CPS.Context))
  iintro Hleft
  iapply bind
  iapply wp_wand $$ Hleft
  iintro %v Hbody
  iapply wp_rec_one .anon binder body closed v
  have reduced : unaryBody .anon binder body v = Expr.substBinder binder v.toExpr body := rfl
  isimp only [reduced]
  iexact Hbody

theorem wp_spawn (child : Value) (result post : Value → IProp GF) :
    ⊢ (∀ c : Location, finishHandle c result -∗
        WP (Expr.app child.toExpr [Expr.lit (.loc c)]) {{ _v, True }}) -∗
      (∀ c : Location, joinHandle c result -∗ post (.lit (.loc c))) -∗
      WP (spawnExpr child) {{ post }} := by
  let body := spawnAfterAlloc child.toExpr (.var "c")
  have bodyClosed : body.Closed (Binder.names [.anon, .named "c"]) := by
    have childClosed := closed_weaken _ child.closed (larger := ["c"]) (by simp)
    simpa [body, spawnAfterAlloc, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using childClosed
  have code : unaryBody .anon (.named "f") spawnBody child =
      Expr.letIn (.named "c") (.alloc (.lit (.int 2))) body := rfl
  iintro Hchild Hreturn
  iunfold spawnExpr, spawnFn
  iapply wp_rec_one .anon (.named "f") spawnBody rfl child
  inext
  isimp only [code]
  iapply wp_spawn_let (.named "c") (.alloc (.lit (.int 2))) body bodyClosed
  have alloc := wp_alloc (GF := GF) ⊤ (size := 2) (by decide)
  have count : Int.toNat 2 = 2 := rfl
  simp only [count] at alloc
  ihave Halloc := alloc
  iapply wp_wand $$ Halloc
  iintro %w ⟨%c, %eq, Hfree, Hcells⟩
  subst w
  have replace : Expr.substBinder (.named "c") (Value.lit (.loc c)).toExpr body =
      spawnAfterAlloc child.toExpr (.lit (.loc c)) := by
    have fixed := subst_eq_self_of_closed _ "c" (.lit (.loc c)) child.closed (by simp)
    simp [body, spawnAfterAlloc, Expr.letIn, Expr.substBinder, Expr.subst, Expr.substEach,
      Binder.names, Binder.name?, List.filterMap, Value.toExpr]
    exact fixed
  inext
  isimp only [replace]
  have vector : List.replicate 2 (Value.lit .poison) = [.lit .poison, .lit .poison] := rfl
  isimp only [vector, mapstoVec] at Hcells
  icases Hcells with ⟨Hflag, Hdata, _⟩
  let fork := Expr.fork (Expr.app child.toExpr [.lit (.loc c)])
  let out := Expr.lit (.loc c)
  let afterFlag := Expr.letIn .anon fork out
  have afterClosed : afterFlag.Closed (Binder.names [.anon, .anon]) := by
    simpa [afterFlag, fork, out, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
      Binder.names, Binder.name?, List.filterMap] using child.closed
  iunfold spawnAfterAlloc
  iapply wp_spawn_let .anon (.write .na1 out (.lit (.int 0))) afterFlag afterClosed
  ihave Hinit := wp_write_na (GF := GF) ⊤ c (.lit .poison)
    (show (Expr.lit (.int 0)).toValue = some (.lit (.int 0)) from rfl) $$ [Hflag]
  · iapply later_intro $$ Hflag
  isimp only [out]
  iapply wp_wand $$ Hinit
  iintro %_ ⟨_, Hflag⟩
  inext
  iunfold Expr.substBinder
  iapply fupd_wp
  have zero : completionValue false = .lit (.int 0) := rfl
  have setup := alloc_spawn_protocol (GF := GF) ⊤ c (.lit .poison) result
  rw [zero] at setup
  imod setup $$ Hflag Hdata Hfree with ⟨Hfinish, Hjoin⟩
  imodintro
  iapply wp_spawn_let .anon fork out rfl
  iunfold fork
  iapply wp_fork_fupd ⊤
  inext
  imodintro
  isplitl [Hchild Hfinish]
  · iapply Hchild $$ %c Hfinish
  · iunfold Expr.substBinder
    inext
    iapply wp_value (show Language.IntoVal out (.lit (.loc c)) from ⟨rfl⟩)
    iapply Hreturn $$ %c Hjoin

private theorem wp_box_protocol_handle (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : Packed.PackedType GF) (c : Location) (ret : Option Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      joinHandle c (fun r => packedBox ty tid [r]) -∗
      (∀ b : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox (joinHandleType ty) tid [b] -∗
        WP (boxHandleOutput (ret.map Value.toExpr) b.toExpr) {{ post }}) -∗
      WP (boxHandleTailWith (ret.map Value.toExpr) (.lit (.loc c))) {{ post }} := by
  let out := fun e => boxHandleOutput (ret.map Value.toExpr) e
  let body := Expr.letIn .anon (.write .na1 (.var "r") (.lit (.loc c))) (out (.var "r"))
  have closed : body.Closed (Binder.names [.anon, .named "r"]) := by
    cases ret with
    | none => rfl
    | some k =>
      have fixed := closed_weaken _ k.closed (larger := ["r"]) (by simp)
      simpa [body, out, boxHandleOutput, Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed,
        Binder.names, Binder.name?, List.filterMap] using fixed
  iintro #HLft #HE Hpool Hlocal Hjoin Hret
  iunfold boxHandleTailWith
  iapply wp_spawn_let (.named "r") (newExpr 1) body closed
  ihave Hnew := type_new_instr (GF := GF) E L 1 (by decide)
  iunfold typedInstruction at Hnew
  ihave Hnew := Hnew $$ %tid HLft HE Hpool Hlocal []
  · iunfold typeCtx
    itrivial
  iapply wp_wand $$ Hnew
  iintro %b ⟨Hpool, Hlocal, Hnew⟩
  have len : Int.toNat 1 = 1 := rfl
  isimp only [len] at Hnew
  icases (type_ctx_value tid b (boxOwnership 1 (uninitOwnership 1))).mp $$ Hnew with Hnew
  cases b
  case' lit literal => cases literal
  case lit.loc l =>
    iunfold boxOwnership at Hnew
    icases Hnew with ⟨Hcells, Hfree⟩
    inext
    icases Hcells with ⟨%vs, Hcells, Hsize⟩
    iunfold uninitOwnership at Hsize
    icases Hsize with %size
    obtain ⟨old, rfl⟩ := List.length_eq_one_iff.mp size
    iunfold mapstoVec at Hcells
    icases Hcells with ⟨Hcell, _⟩
    let address : Value := .lit (.loc l)
    have code : Expr.substBinder (.named "r") address.toExpr body =
        .letIn .anon (.write .na1 (.lit (.loc l)) (.lit (.loc c))) (out (.lit (.loc l))) := by
      cases ret with
      | none => rfl
      | some k =>
        have fixed := subst_eq_self_of_closed _ "r" address.toExpr k.closed (by simp)
        simpa [body, out, boxHandleOutput, Expr.letIn, Expr.substBinder, Expr.subst, Expr.substEach,
          Binder.names, Binder.name?, List.filterMap] using And.intro fixed (show address.toExpr = Expr.lit (.loc l) from rfl)
    have outClosed : (out address.toExpr).Closed (Binder.names [.anon, .anon]) := by
      cases ret with
      | none => rfl
      | some k =>
        simpa [out, boxHandleOutput, address, Value.toExpr, Expr.Closed, Expr.isClosed, Expr.areClosed,
          Binder.names, Binder.name?, List.filterMap] using k.closed
    simp only [address] at code
    isimp only [code]
    iapply wp_spawn_let .anon (.write .na1 (.lit (.loc l)) (.lit (.loc c))) (out (.lit (.loc l))) outClosed
    ihave Hwrite := wp_write_na (GF := GF) ⊤ l old
      (show (Expr.lit (.loc c)).toValue = some (.lit (.loc c)) from rfl) $$ [Hcell]
    · iapply later_intro $$ Hcell
    iapply wp_wand $$ Hwrite
    iintro %_ ⟨_, Hcell⟩
    inext
    iunfold Expr.substBinder
    isimp only [out]
    ihave Hret := Hret $$ %address Hpool Hlocal
    isimp only [address, Value.toExpr] at Hret
    iapply Hret
    have packed : packedBox (joinHandleType ty) tid [.lit (.loc l)] =
        boxOwnership 1 (joinHandleOwnership ty) tid [.lit (.loc l)] := rfl
    isimp only [packed, boxOwnership]
    isplitr [Hfree]
    · inext
      iexists [.lit (.loc c)]
      iunfold mapstoVec, joinHandleOwnership
      iframe Hcell Hjoin
      itrivial
    · inext
      iexact Hfree
  all_goals
    iunfold boxOwnership at Hnew
    icases Hnew with ⟨⟩

theorem wp_spawn_box_with (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : Packed.PackedType GF) (child : Value) (ret : Option Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      (∀ c : Location, finishHandle c (fun r => packedBox ty tid [r]) -∗
        WP (Expr.app child.toExpr [Expr.lit (.loc c)]) {{ _v, True }}) -∗
      (∀ b : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
        packedBox (joinHandleType ty) tid [b] -∗
        WP (boxHandleOutput (ret.map Value.toExpr) b.toExpr) {{ post }}) -∗
      WP (spawnBoxWith (ret.map Value.toExpr) child.toExpr) {{ post }} := by
  let result := fun r => packedBox ty tid [r]
  let tail := boxHandleTailWith (ret.map Value.toExpr) (.var "join")
  have closed : tail.Closed (Binder.names [.anon, .named "join"]) := by
    cases ret with
    | none => rfl
    | some k =>
      have fixed := closed_weaken _ k.closed (larger := ["r", "join"]) (by simp)
      simpa [tail, boxHandleTailWith, boxHandleOutput, Expr.letIn, Expr.Closed, Expr.isClosed,
        Expr.areClosed, Binder.names, Binder.name?, List.filterMap, newExpr, newFn, Value.toExpr] using fixed
  iintro #HLft #HE Hpool Hlocal Hchild Hret
  iunfold spawnBoxWith
  iapply wp_spawn_let (.named "join") (Expr.app spawnFn.toExpr [child.toExpr]) tail closed
  ihave Hspawn := wp_spawn child result
    (fun w => iprop(∃ c : Location, ⌜w = .lit (.loc c)⌝ ∗ joinHandle c result)) $$ Hchild []
  · iintro %c Hjoin
    iexists c
    iframe Hjoin
    ipureintro
    rfl
  iunfold spawnExpr at Hspawn
  iapply wp_wand $$ Hspawn
  iintro %w ⟨%c, %eq, Hjoin⟩
  subst w
  inext
  have code : Expr.substBinder (.named "join") (Value.lit (.loc c)).toExpr tail =
      boxHandleTailWith (ret.map Value.toExpr) (.lit (.loc c)) := by
    cases ret with
    | none => rfl
    | some k =>
      have fixed := subst_eq_self_of_closed _ "join" (.lit (.loc c)) k.closed (by simp)
      simpa [tail, boxHandleTailWith, boxHandleOutput, Expr.letIn, Expr.substBinder, Expr.subst,
        Expr.substEach, Binder.names, Binder.name?, List.filterMap, newExpr, newFn, Value.toExpr] using fixed
  isimp only [code]
  iapply wp_box_protocol_handle E L tid ty c ret post $$ HLft HE Hpool Hlocal Hjoin Hret

theorem wp_spawn_box (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : Packed.PackedType GF) (child : Value) (frame : IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      (∀ c : Location, finishHandle c (fun r => packedBox ty tid [r]) -∗
        WP (Expr.app child.toExpr [Expr.lit (.loc c)]) {{ _v, True }}) -∗ frame -∗
      WP (spawnBoxExpr child) {{ b, NonAtomicInvariant.own tid ⊤ ∗ localCtx L ∗
        packedBox (joinHandleType ty) tid [b] ∗ frame }} := by
  iintro #HLft #HE Hpool Hlocal Hchild Hframe
  iunfold spawnBoxExpr
  have run := wp_spawn_box_with E L tid ty child none
    (fun b => iprop(NonAtomicInvariant.own tid ⊤ ∗ localCtx L ∗
      packedBox (joinHandleType ty) tid [b] ∗ frame))
  simp only [Option.map_none, boxHandleOutput] at run
  iapply run $$ HLft HE Hpool Hlocal Hchild [Hframe]
  iintro %b Hpool Hlocal Hbox
  iapply wp_value (show Language.IntoVal b.toExpr b from ⟨rfl⟩)
  iframe

theorem wp_join_box_body (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : Packed.PackedType GF) (k box : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (joinHandleType ty) tid [box] -∗
      (∀ v : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [v] -∗
        WP (Expr.app k.toExpr [v.toExpr]) {{ post }}) -∗
      WP (joinBoxBody k.toExpr box.toExpr) {{ post }} := by
  iintro #HLft #HE Hpool Hlocal Hbox Hreturn
  have packed : packedBox (joinHandleType ty) tid [box] =
      boxOwnership 1 (joinHandleOwnership ty) tid [box] := rfl
  isimp only [packed] at Hbox
  cases box
  case' lit literal => cases literal
  case lit.loc l =>
    let address := Expr.lit (.loc l)
    let load := Expr.read .na1 address
    let afterLoad := joinBoxAfterLoad k.toExpr address (.var "c'")
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨Hcells, Hfree⟩
    icases Hcells with ⟨%vs, Hcells, Hjoin⟩
    have sized : (▷ joinHandleOwnership ty tid vs) ⊢
        (▷ ⌜vs.length = 1⌝) ∗ (▷ joinHandleOwnership ty tid vs) :=
      (later_mono ((and_intro (join_handle_size ty tid vs) .rfl).trans
        persistent_and_sep_mp)).trans later_sep.mp
    icases sized $$ Hjoin with ⟨Hsize, Hjoin⟩
    iapply fupd_wp
    imod Hsize with %size
    obtain ⟨handle, rfl⟩ := List.length_eq_one_iff.mp size
    iunfold mapstoVec at Hcells
    icases Hcells with ⟨Hcell, _⟩
    imodintro
    have afterClosed : afterLoad.Closed (Binder.names [.anon, .named "c'"]) := by
      have closed := closed_weaken _ k.closed (larger := ["r", "c'"]) (by simp)
      have joinClosed : joinBody.isClosed ["join", "c", "c'"] = true := rfl
      simpa [afterLoad, joinBoxAfterLoad, address, joinFn, deleteExpr, deleteFn, Value.toExpr,
        Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?,
        List.filterMap, joinClosed] using closed
    have body : joinBoxBody k.toExpr (Value.lit (.loc l)).toExpr =
        Expr.letIn (.named "c'") load afterLoad := rfl
    isimp only [body]
    iapply wp_spawn_let (.named "c'") load afterLoad afterClosed
    isimp only [load, address]
    ihave Hstep : (|={⊤}[⊤]▷=> joinHandleOwnership ty tid [handle] ∗ freeable l 1 1) $$ [Hjoin Hfree]
    · iapply step_fupd_intro LawfulSet.subset_refl
      inext
      iframe Hjoin Hfree
    ihave Hload := wp_read_na (GF := GF) ⊤ l 1 handle $$ Hcell
    ihave Hload := wp_frame_step_l (E₁ := ⊤) (E₂ := ⊤) (e := Expr.read .na1 (.lit (.loc l)))
      rfl LawfulSet.subset_refl $$ [$Hstep $Hload]
    iapply wp_wand $$ Hload
    iintro %w ⟨⟨Hjoin, Hfree⟩, %eq, Hcell⟩
    subst w
    inext
    cases handle
    case' lit literal => cases literal
    case lit.loc c =>
      iunfold joinHandleOwnership at Hjoin
      let afterJoin := Expr.letIn .anon (deleteExpr 1 address) (.app k.toExpr [.var "r"])
      have afterJoinClosed : afterJoin.Closed (Binder.names [.anon, .named "r"]) := by
        have closed := closed_weaken _ k.closed (larger := ["r"]) (by simp)
        simpa [afterJoin, address, deleteExpr, deleteFn, Value.toExpr, Expr.letIn, Expr.Closed,
          Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?, List.filterMap] using closed
      have reduce : Expr.substBinder (.named "c'") (Value.lit (.loc c)).toExpr afterLoad =
          .letIn (.named "r") (joinExpr c) afterJoin := by
        have fixed := subst_eq_self_of_closed _ "c'" (.lit (.loc c)) k.closed (by simp)
        simp [afterLoad, afterJoin, joinBoxAfterLoad, joinExpr, joinFn, joinBody, joinSuccess, address,
          deleteExpr, deleteFn, Expr.letIn, Expr.substBinder, Expr.subst, Expr.substEach,
          Binder.names, Binder.name?, List.filterMap, Value.toExpr]
        exact fixed
      isimp only [reduce]
      iapply wp_spawn_let (.named "r") (joinExpr c) afterJoin afterJoinClosed
      ihave Hjoined := wp_join c (fun r => packedBox ty tid [r]) (iprop(True)) $$ Hjoin []
      · itrivial
      iapply wp_wand $$ Hjoined
      iintro %v ⟨Hresult, _⟩
      let jump := Expr.app k.toExpr [v.toExpr]
      have jumpClosed : jump.Closed (Binder.names [.anon, .anon]) := by
        simp [jump, Expr.Closed, Expr.isClosed, Expr.areClosed,
          Binder.names, Binder.name?, List.filterMap, k.closed, v.closed]
      have reduce : Expr.substBinder (.named "r") v.toExpr afterJoin =
          .letIn .anon (deleteExpr 1 address) jump := by
        have fixed := subst_eq_self_of_closed _ "r" v.toExpr k.closed (by simp)
        simp [afterJoin, jump, address, deleteExpr, deleteFn, Expr.letIn, Expr.substBinder,
          Expr.subst, Expr.substEach, Binder.names, Binder.name?, List.filterMap, Value.toExpr]
        exact fixed
      inext
      isimp only [reduce]
      iapply wp_spawn_let .anon (deleteExpr 1 address) jump jumpClosed
      have del := type_delete_instr E L 1 (uninitOwnership (GF := GF) 1)
        (uninit_ownership_has_size 1) address
      have size : (↑(1 : Nat) : Int) = 1 := rfl
      simp only [size] at del
      ihave Hdelete := del
      iunfold typedInstruction at Hdelete
      ihave Hdelete := Hdelete $$ %tid HLft HE Hpool Hlocal [Hcell Hfree]
      · have asInput : boxOwnership 1 (uninitOwnership 1) tid [.lit (.loc l)] ⊢
            typeCtx tid [.hasty address (boxOwnership 1 (uninitOwnership 1))] :=
          (type_ctx_value tid (.lit (.loc l)) (boxOwnership 1 (uninitOwnership 1))).mpr
        iapply asInput
        iunfold boxOwnership
        isplitr [Hfree]
        · inext
          iexists [.lit (.loc c)]
          isimp only [mapstoVec, uninitOwnership]
          iframe Hcell
          itrivial
        · inext
          iexact Hfree
      iapply wp_wand $$ Hdelete
      iintro %_ ⟨Hpool, Hlocal, _⟩
      inext
      iunfold Expr.substBinder, jump
      iapply Hreturn $$ %v Hpool Hlocal Hresult
    all_goals
      iunfold joinHandleOwnership at Hjoin
      icases Hjoin with ⟨⟩
  all_goals
    iunfold boxOwnership at Hbox
    icases Hbox with ⟨⟩

omit [TypeG GF] [TokenG GF] in
theorem join_box_body_subst (k box : Value) :
    (joinBoxBody (.var "return") (.var "c")).substValues
      [.anon, .named "return", .named "c"] [joinBoxFn, k, box] =
        some (joinBoxBody k.toExpr box.toExpr) := by
  have fixed := subst_eq_self_of_closed _ "return" k.toExpr box.closed (by simp)
  simpa [joinBoxBody, joinBoxAfterLoad, joinFn, joinBody, joinSuccess, deleteExpr, deleteFn,
    Value.toExpr, Expr.letIn, Expr.substValues, Expr.substList, Expr.substBinder, Expr.subst,
    Expr.substEach, Binder.names, Binder.name?, List.filterMap] using fixed

theorem wp_join_box (E : ExternalCtx) (L : LocalCtx) (tid : NaInvPoolName)
    (ty : Packed.PackedType GF) (k box : Value) (post : Value → IProp GF) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗
      packedBox (joinHandleType ty) tid [box] -∗
      (∀ v : Value, NonAtomicInvariant.own tid ⊤ -∗ localCtx L -∗ packedBox ty tid [v] -∗
        WP (Expr.app k.toExpr [v.toExpr]) {{ post }}) -∗ WP (joinBoxExpr k box) {{ post }} := by
  have step := wp_rec_values (GF := GF) .anon [.named "return", .named "c"]
    (joinBoxBody (.var "return") (.var "c")) rfl [k, box] (join_box_body_subst k box) post
  simp only [List.map_cons, List.map_nil] at step
  iintro HLft HE Hpool Hlocal Hbox Hreturn
  iunfold joinBoxExpr, joinBoxFn
  iapply step
  inext
  iapply wp_join_box_body E L tid ty k box post $$ HLft HE Hpool Hlocal Hbox Hreturn

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
