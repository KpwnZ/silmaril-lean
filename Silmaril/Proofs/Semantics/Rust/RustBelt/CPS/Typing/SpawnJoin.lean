module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Join.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Iris.Std Iris.ProgramLogic
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF] [TokenG GF]
local bi (IProp GF)

private theorem atomic_flag_load (c : Location) :
    Language.Atomic .WeaklyAtomic (Expr.read .sc (.lit (.loc c))) := by
  apply Language.stronglyAtomic_atomic
  constructor
  intro _ _ _ _ _ prim
  have subredex : EctxLanguage.SubredexesAreValues (Expr.read .sc (.lit (.loc c))) := by
    apply EctxItemLanguage.subredexes_are_values
    intro frame e eq
    change Expr.read .sc (.lit (.loc c)) = frame.fill e at eq
    cases frame <;> simp [ContextItem.fill] at eq
    rw [← eq.2]
    rfl
  obtain ⟨_, head⟩ := EctxLanguage.baseStep_of_primStep prim subredex
  cases head with
  | control h => cases h
  | readSc =>
    rename_i n v lookup
    change v.toExpr.toValue.isSome = true
    simp

private theorem wp_join_poll (γf γj : GName) (c : Location) (stored : Value → IProp GF) :
    ⊢ inv spawnN (spawnInvariant γf γj c stored) -∗ token γj -∗
      WP (Expr.read .sc (.lit (.loc c))) {{ flag,
        (⌜flag = completionValue false⌝ ∗ token γj) ∨
        (⌜flag = completionValue true⌝ ∗
          ∃ v, mapsto c 1 (completionValue true) ∗ mapsto (c.shift 1) 1 v ∗ stored v) }} := by
  iintro #Hinv Hj
  letI := atomic_flag_load c
  let reduced : CoPset := ⊤ \ ↑spawnN
  iapply wp_atomic (E2 := reduced)
  imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hinv with ⟨Hstate, Hclose⟩
  iunfold spawnInvariant at Hstate
  icases Hstate with (⟨_, >Hduplicate⟩ | ⟨%done, Hflag, Hstate⟩)
  · ihave %bad := token_exclusive γj $$ [$Hj $Hduplicate]
    exact bad.elim
  · let payload : IProp GF :=
      iprop(if done then ∃ v, mapsto (c.shift 1) 1 v ∗ stored v ∗ token γf else True)
    ihave Hstep : (|={reduced}[reduced]▷=> payload) $$ [Hstate]
    · iapply step_fupd_intro LawfulSet.subset_refl
      iunfold payload
      iexact Hstate
    imodintro
    ihave Hread := wp_read_sc (GF := GF) reduced c 1 (completionValue done) $$ Hflag
    ihave Hread := wp_frame_step_l (E₁ := reduced) (E₂ := reduced) (e := Expr.read .sc (.lit (.loc c)))
      rfl LawfulSet.subset_refl $$ [$Hstep $Hread]
    iapply wp_wand $$ Hread
    iintro %w ⟨Hpayload, %eq, Hflag⟩
    subst w
    cases done with
    | false =>
      imod Hclose $$ [Hflag] with _
      · inext
        iunfold spawnInvariant
        iright
        iexists false
        iframe Hflag
        isimp only [Bool.false_eq_true, ite_false]
        itrivial
      imodintro
      ileft
      iframe Hj
      ipureintro
      rfl
    | true =>
      iunfold payload at Hpayload
      isimp only [ite_true] at Hpayload
      icases Hpayload with ⟨%v, Hdata, Hstored, Hf⟩
      imod Hclose $$ [Hf Hj] with _
      · inext
        iunfold spawnInvariant
        ileft
        iframe Hf Hj
      imodintro
      iright
      isplit
      · ipureintro
        rfl
      · iexists v
        iframe Hflag Hdata Hstored

omit [TokenG GF] in
private theorem wp_join_let (binder : Binder) (left body : Expr)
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

omit [TokenG GF] in
private theorem wp_read_join_data (c : Location) (v : Value) :
    mapsto (GF := GF) (c.shift 1) 1 v ⊢
      WP (Expr.read .na1 (.binOp .offset (.lit (.loc c)) (.lit (.int 1))))
        {{ w, ⌜w = v⌝ ∗ mapsto (c.shift 1) 1 v }} := by
  let path := Expr.binOp .offset (.lit (.loc c)) (.lit (.int 1))
  have bind :
      WP path {{ l, WP (Expr.read .na1 l.toExpr) {{ w, ⌜w = v⌝ ∗ mapsto (c.shift 1) 1 v }} }} ⊢
        WP (Expr.read .na1 path) {{ w, ⌜w = v⌝ ∗ mapsto (c.shift 1) 1 v }} :=
    wp_bind (EvContext.fill ([.read .na1] : CPS.Context))
  iintro Hcell
  iapply bind
  ihave Hpath := wp_eval_path (GF := GF) ⊤ path (.lit (.loc (c.shift 1))) rfl
  iapply wp_wand $$ Hpath
  iintro %l %eq
  subst l
  isimp only [show (Value.lit (.loc (c.shift 1))).toExpr = Expr.lit (.loc (c.shift 1)) from rfl]
  iapply wp_read_na ⊤ (c.shift 1) 1 v
  iapply later_intro $$ Hcell

omit [TokenG GF] in
private theorem wp_join_success (c : Location) (v : Value) (result : Value → IProp GF)
    (frame : IProp GF) :
    ⊢ mapsto c 1 (completionValue true) -∗ mapsto (c.shift 1) 1 v -∗ freeable c 1 2 -∗
      result v -∗ frame -∗ WP (joinSuccess (.lit (.loc c))) {{ w, result w ∗ frame }} := by
  let read := Expr.read .na1 (.binOp .offset (.lit (.loc c)) (.lit (.int 1)))
  let free := Expr.free (.lit (.int 2)) (.lit (.loc c))
  let afterRead := Expr.letIn .anon free (.var "v")
  iintro Hflag Hcell Hfree Hresult Hframe
  iunfold joinSuccess
  iapply wp_join_let (.named "v") read afterRead rfl
  isimp only [read]
  ihave Hread := wp_read_join_data c v $$ Hcell
  iapply wp_wand $$ Hread
  iintro %w ⟨%eq, Hcell⟩
  subst w
  have body : Expr.substBinder (.named "v") v.toExpr afterRead =
      Expr.letIn .anon free v.toExpr := rfl
  isimp only [body]
  inext
  have closed : v.toExpr.Closed (Binder.names [.anon, .anon]) := v.closed
  iapply wp_join_let .anon free v.toExpr closed
  have code : Expr.free (.lit (.int ([completionValue true, v] : List Value).length))
      (.lit (.loc c)) = free := rfl
  have release := wp_free (GF := GF) ⊤ c [completionValue true, v]
  rw [code] at release
  ihave Hrelease := release $$ [Hflag Hcell Hfree]
  · isplitr [Hfree]
    · iunfold mapstoVec
      iframe Hflag
      iunfold mapstoVec
      iframe Hcell
      iunfold mapstoVec
      itrivial
    · iexact Hfree
  iapply wp_wand $$ Hrelease
  iintro %_ _
  inext
  iunfold Expr.substBinder
  iapply wp_value (show Language.IntoVal v.toExpr v from ⟨rfl⟩)
  iframe Hresult Hframe

omit [TokenG GF] in
private theorem wp_join_branch (done : Bool) (retry ready : Expr) (post : Value → IProp GF) :
    (▷ WP (if done then ready else retry) {{ post }}) ⊢
      WP (Expr.case (completionValue done).toExpr [retry, ready]) {{ post }} := by
  letI : Inhabited Heap := ⟨Heap.empty⟩
  have step : ControlStep (Expr.case (completionValue done).toExpr [retry, ready])
      (if done then ready else retry) := by
    cases done <;> exact .case (by decide) rfl
  have base (heap : Heap) :
      BaseStep.Reducible (Expr.case (completionValue done).toExpr [retry, ready], heap) :=
    ⟨[], _, heap, [], rfl, .control step⟩
  refine .trans ?_ (wp_lift_pure_det_step_no_fork (E := ⊤) (s := .NotStuck) ⊤
    (e₂ := if done then ready else retry)
    (fun heap => EctxLanguage.primStep_reducible_of_baseStep_reducible (base heap)) ?_)
  · iintro H
    iapply step_fupd_intro LawfulSet.subset_refl
    inext
    iintro _
    iexact H
  · intro heap obs e next children prim
    obtain ⟨hobs, head⟩ := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible (base heap) prim
    cases done <;> cases head with
    | control control =>
      cases control with
      | case _ index => exact ⟨hobs, rfl, (Option.some.inj index).symm, rfl⟩

private theorem wp_join_loop (γf γj : GName) (c : Location)
    (stored result : Value → IProp GF) (frame : IProp GF) :
    ⊢ inv spawnN (spawnInvariant γf γj c stored) -∗ (□ ∀ v, stored v -∗ result v) -∗
      token γj -∗ freeable c 1 2 -∗ frame -∗ WP (joinExpr c) {{ v, result v ∗ frame }} := by
  let retry := joinExpr c
  let ready := joinSuccess (.lit (.loc c))
  let poll := Expr.read .sc (.lit (.loc c))
  have body : unaryBody (.named "join") (.named "c") joinBody (.lit (.loc c)) =
      .case poll [retry, ready] := rfl
  have bind :
      WP poll {{ w, WP (Expr.case w.toExpr [retry, ready]) {{ v, result v ∗ frame }} }} ⊢
        WP (Expr.case poll [retry, ready]) {{ v, result v ∗ frame }} :=
    wp_bind (EvContext.fill ([.case [retry, ready]] : CPS.Context))
  iintro #Hinv #Hconvert
  iloeb as IH
  iintro Hj Hfree Hframe
  iunfold joinExpr, joinFn
  have beta := wp_rec_one (GF := GF) (.named "join") (.named "c") joinBody rfl (.lit (.loc c))
    (fun v => iprop(result v ∗ frame))
  have address : (Value.lit (.loc c)).toExpr = Expr.lit (.loc c) := rfl
  rw [address] at beta
  iapply beta
  inext
  isimp only [body]
  iapply bind
  ihave Hpoll := wp_join_poll γf γj c stored $$ Hinv Hj
  isimp only [poll]
  iapply wp_wand $$ Hpoll
  iintro %flag (⟨%no, Hj⟩ | ⟨%yes, %v, Hflag, Hdata, Hstored⟩)
  · subst flag
    iapply wp_join_branch false retry ready
    inext
    isimp only [Bool.false_eq_true, ite_false, retry]
    iapply IH $$ Hj Hfree Hframe
  · subst flag
    iapply wp_join_branch true retry ready
    inext
    isimp only [ite_true, ready]
    iapply wp_join_success c v result frame $$ Hflag Hdata Hfree [Hstored] Hframe
    iapply Hconvert $$ %v Hstored

theorem wp_join (c : Location) (result : Value → IProp GF) (frame : IProp GF) :
    ⊢ joinHandle c result -∗ frame -∗ WP (joinExpr c) {{ v, result v ∗ frame }} := by
  iunfold joinHandle
  iintro ⟨%γf, %γj, %stored, Hj, Hfree, #Hinv, #Hconvert⟩ Hframe
  iapply wp_join_loop γf γj c stored result frame $$ Hinv Hconvert Hj Hfree Hframe

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
