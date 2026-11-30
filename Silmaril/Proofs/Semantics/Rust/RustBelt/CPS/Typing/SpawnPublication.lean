module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Protocol.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.CallOnce.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Lifting.Thms
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing
open Iris Iris.BI Iris.Std Iris.ProgramLogic
open Operational (Location)

variable {GF : BundledGFunctors}
local bi (IProp GF)

section Heap

variable [LRustG GF]

private theorem atomic_completion_store (c : Location) :
    Language.Atomic .WeaklyAtomic (Expr.write .sc (.lit (.loc c)) (.lit (.int 1))) := by
  apply Language.stronglyAtomic_atomic
  constructor
  intro _ _ _ _ _ prim
  have subredex : EctxLanguage.SubredexesAreValues
      (Expr.write .sc (.lit (.loc c)) (.lit (.int 1))) := by
    apply EctxItemLanguage.subredexes_are_values
    intro frame e eq
    change Expr.write .sc (.lit (.loc c)) (.lit (.int 1)) = frame.fill e at eq
    cases frame <;> simp [ContextItem.fill] at eq
    · rw [← eq.2.1]
      rfl
    · rw [← eq.2.2]
      rfl
  obtain ⟨_, head⟩ := EctxLanguage.baseStep_of_primStep prim subredex
  cases head with
  | control h => cases h
  | writeSc => rfl

private theorem wp_finish_seq (left body : Expr) (closed : body.Closed []) (post : Value → IProp GF) :
    (WP left {{ _v, ▷ WP body {{ post }} }}) ⊢ WP (Expr.letIn .anon left body) {{ post }} := by
  let next : Value := .recursive .anon [.anon] body closed
  have bind :
      WP left {{ v, WP (Expr.app next.toExpr [v.toExpr]) {{ post }} }} ⊢
        WP (Expr.letIn .anon left body) {{ post }} :=
    wp_bind (EvContext.fill ([.appR next [] []] : CPS.Context))
  iintro Hleft
  iapply bind
  iapply wp_wand $$ Hleft
  iintro %v Hbody
  iapply wp_rec_one .anon .anon body closed v
  iunfold unaryBody, Expr.substBinder
  iexact Hbody

end Heap

private theorem wp_result_store [TypeG GF] (c : Location) (old v : Value) :
    ▷ mapsto (GF := GF) (c.shift 1) 1 old ⊢
      WP (Expr.write .na1 (.binOp .offset (.lit (.loc c)) (.lit (.int 1))) v.toExpr)
        {{ _v, mapsto (c.shift 1) 1 v }} := by
  let path := Expr.binOp .offset (.lit (.loc c)) (.lit (.int 1))
  have bind :
      WP path {{ l, WP (Expr.write .na1 l.toExpr v.toExpr) {{ _v, mapsto (c.shift 1) 1 v }} }} ⊢
        WP (Expr.write .na1 path v.toExpr) {{ _v, mapsto (c.shift 1) 1 v }} :=
    wp_bind (EvContext.fill ([.writeL .na1 v.toExpr] : CPS.Context))
  iintro Hcell
  iapply bind
  ihave Hpath := wp_eval_path (GF := GF) ⊤ path (.lit (.loc (c.shift 1))) rfl
  iapply wp_wand $$ Hpath
  iintro %l %eq
  subst l
  isimp only [show (Value.lit (.loc (c.shift 1))).toExpr = Expr.lit (.loc (c.shift 1)) from rfl]
  have store := wp_write_na (GF := GF) ⊤ (c.shift 1) old (toValue_toExpr v)
  ihave Hstore := store $$ Hcell
  iapply wp_wand $$ Hstore
  iintro %_ ⟨_, Hcell⟩
  iexact Hcell

section Protocol

variable [LRustG GF] [TokenG GF]

theorem alloc_spawn_protocol (E : CoPset) (c : Location) (old : Value) (result : Value → IProp GF) :
    ⊢ mapsto c 1 (completionValue false) -∗ mapsto (c.shift 1) 1 old -∗ freeable c 1 2 ={E}=∗
      finishHandle c result ∗ joinHandle c result := by
  iintro Hflag Hdata Hfree
  imod token_alloc (GF := GF) with ⟨%γf, Hf⟩
  imod token_alloc (GF := GF) with ⟨%γj, Hj⟩
  imod inv_alloc spawnN E (spawnInvariant γf γj c result) $$ [Hflag] with #Hinv
  · inext
    iunfold spawnInvariant
    iright
    iexists false
    iframe Hflag
    isimp only [Bool.false_eq_true, ite_false]
    itrivial
  imodintro
  iunfold finishHandle, joinHandle
  isplitl [Hf Hdata]
  · iexists γf, γj, old
    iframe Hf Hdata Hinv
  · iexists γf, γj, result
    iframe Hj Hfree Hinv
    iintro !> %v Hr
    iexact Hr

private theorem wp_signal_completion (γf γj : GName) (c : Location) (result : Value → IProp GF)
    (v : Value) :
    ⊢ inv spawnN (spawnInvariant γf γj c result) -∗ token γf -∗ mapsto (c.shift 1) 1 v -∗
      result v -∗ WP (Expr.write .sc (.lit (.loc c)) (.lit (.int 1))) {{ _v, True }} := by
  iintro #Hinv Hf Hdata Hresult
  letI := atomic_completion_store c
  let reduced : CoPset := ⊤ \ ↑spawnN
  iapply wp_atomic (E2 := reduced)
  imod inv_acc (E := ⊤) CoPset.subseteq_top $$ Hinv with ⟨Hstate, Hclose⟩
  iunfold spawnInvariant at Hstate
  icases Hstate with (⟨>Hduplicate, _⟩ | ⟨%done, Hflag, Hstate⟩)
  · ihave %bad := token_exclusive γf $$ [$Hf $Hduplicate]
    exact bad.elim
  · cases done with
    | true =>
      letI : Inhabited Value := ⟨.lit .poison⟩
      isimp only [ite_true] at Hstate
      icases Hstate with ⟨%_, _, _, >Hduplicate⟩
      ihave %bad := token_exclusive γf $$ [$Hf $Hduplicate]
      exact bad.elim
    | false =>
      imodintro
      have store := wp_write_sc (GF := GF) reduced c (completionValue false)
        (show (Expr.lit (.int 1)).toValue = some (.lit (.int 1)) from rfl)
      ihave Hstore := store $$ Hflag
      iapply wp_wand $$ Hstore
      iintro %_ ⟨_, Hflag⟩
      imod Hclose $$ [Hflag Hdata Hresult Hf] with _
      · inext
        iunfold spawnInvariant
        iright
        iexists true
        have flag : completionValue true = .lit (.int 1) := rfl
        isimp only [flag, ite_true]
        iframe Hflag
        iexists v
        iframe
      imodintro
      itrivial

end Protocol

theorem wp_finish [TypeG GF] [TokenG GF] (c : Location) (v : Value) (result : Value → IProp GF)
    (frame : IProp GF) :
    ⊢ finishHandle c result -∗ result v -∗ frame -∗
      WP (Expr.app finishFn.toExpr [(Value.lit (.loc c)).toExpr, v.toExpr])
        {{ w, ⌜w = .lit .poison⌝ ∗ frame }} := by
  let address : Value := .lit (.loc c)
  let writeData := Expr.write .na1 (.binOp .offset (.lit (.loc c)) (.lit (.int 1))) v.toExpr
  let signal := Expr.write .sc (.lit (.loc c)) (.lit (.int 1))
  let afterData := Expr.letIn .anon signal (.lit .poison)
  have code : finishBody.substValues [.anon, .named "c", .named "v"] [finishFn, address, v] =
      some (.letIn .anon writeData afterData) := by
    have fixed := subst_eq_self_of_closed _ "c" address.toExpr v.closed (by simp)
    simp [finishBody, writeData, afterData, signal, address, Expr.letIn, Expr.substValues,
      Expr.substList, Expr.substBinder, Expr.subst, Expr.substEach, Binder.names, Binder.name?,
      List.filterMap, fixed]
    rfl
  have closed : afterData.Closed [] := rfl
  iunfold finishHandle
  iintro ⟨%γf, %γj, %old, Hf, Hdata, #Hinv⟩ Hresult Hframe
  have step := wp_rec_values (GF := GF) .anon [.named "c", .named "v"] finishBody rfl
    [address, v] code (fun w => iprop(⌜w = .lit .poison⌝ ∗ frame))
  simp only [List.map_cons, List.map_nil, address] at step
  iunfold finishFn
  iapply step
  inext
  iapply wp_finish_seq writeData afterData closed
  isimp only [writeData]
  ihave Hwrite := wp_result_store (GF := GF) c old v $$ [Hdata]
  · iapply later_intro $$ Hdata
  iapply wp_wand $$ Hwrite
  iintro %_ Hdata
  inext
  iapply wp_finish_seq signal (.lit .poison) rfl
  isimp only [signal]
  ihave Hsignal := wp_signal_completion γf γj c result v $$ Hinv Hf Hdata Hresult
  iapply wp_wand $$ Hsignal
  iintro %_ _
  inext
  iapply wp_value (show Language.IntoVal (Expr.lit .poison) (Value.lit .poison) from ⟨rfl⟩)
  iframe Hframe
  ipureintro
  rfl

theorem finish_result_publication [TypeG GF] [TokenG GF] (ty : Packed.PackedType GF)
    (parent : NaInvPoolName) (c : Location) :
    finishHandle c (fun r => packedBox ty parent [r]) ⊢
      spawnFinishResult ty parent finishFn (.lit (.loc c)) := by
  iintro Hfinish
  iunfold spawnFinishResult
  iintro %child %r Hpool Hresult
  ihave Hfinish := wp_finish c r (fun r => packedBox ty parent [r])
    (NonAtomicInvariant.own child ⊤) $$ Hfinish Hresult Hpool
  iapply wp_wand $$ Hfinish
  iintro %_ _
  itrivial

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
