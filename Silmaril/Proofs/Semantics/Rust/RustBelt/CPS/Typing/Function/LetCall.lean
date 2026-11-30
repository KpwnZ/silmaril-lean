module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.LetCall.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Iris.Std Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem invoke_closed (p : Expr) (ps : List Expr) (closedP : p.Closed [])
    (closedPs : ∀ path ∈ ps, path.Closed []) :
    (letCallInvoke p ps).Closed (Binder.names [.named "_k"]) := by
  have fn := closed_weaken _ closedP (larger := ["_k"]) (by simp)
  have args : Expr.areClosed ["_k"] ps = true := by
    induction ps with
    | nil => rfl
    | cons path paths ih =>
      exact Bool.and_eq_true_iff.mpr
        ⟨closed_weaken _ (closedPs path List.mem_cons_self) (by simp),
          ih (fun path mem => closedPs path (List.mem_cons_of_mem _ mem))⟩
  have wrapper : (Expr.recursive .anon [.named "_r"]
      (.letIn .anon endLifetimeExpr (.app (.var "_k") [.var "_r"]))).Closed ["_k"] := rfl
  change (p.isClosed ["_k"] && (_ && Expr.areClosed ["_k"] ps)) = true
  exact Bool.and_eq_true_iff.mpr ⟨fn, Bool.and_eq_true_iff.mpr ⟨wrapper, args⟩⟩

private theorem invoke_subst (p : Expr) (ps : List Expr) (closedP : p.Closed [])
    (closedPs : ∀ path ∈ ps, path.Closed []) (k : Value) :
    Expr.substBinder (.named "_k") k.toExpr (letCallInvoke p ps) = callPaths p ps k := by
  have fn := subst_eq_self_of_closed _ "_k" k.toExpr closedP (by simp)
  have args : Expr.substEach "_k" k.toExpr ps = ps := by
    induction ps with
    | nil => rfl
    | cons path paths ih =>
      have fixed := subst_eq_self_of_closed _ "_k" k.toExpr (closedPs path List.mem_cons_self) (by simp)
      simp only [Expr.substEach, fixed, ih (fun path mem => closedPs path (List.mem_cons_of_mem _ mem))]
  simp [letCallInvoke, callPaths, endCallCont, endCallBody, endLifetimeExpr, Expr.letIn,
    Expr.substBinder, Expr.subst, Expr.substEach, Binder.names, Binder.name?, fn, args]
  rfl

private theorem continuation_result_subst (b : Binder) (e : Expr)
    (closed : e.Closed (Binder.names [b])) (k : Value) (vs : Vector Value 1) :
    continuationBody (.named "_k") (Vector.singleton b) e k vs =
      Expr.substBinder b vs[0].toExpr e := by
  let r := vs[0]
  have singleton : vs = Vector.singleton r := by
    apply Vector.ext
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (Vector.getElem_singleton _).symm
  have values : vs.toList = [r] := congrArg Vector.toList singleton
  have closedResult : (Expr.substBinder b r.toExpr e).Closed [] := by
    cases b with
    | anon => exact closed
    | named name => exact closed_subst e name r.toExpr r.closed closed
  have fixed := subst_eq_self_of_closed _ "_k" k.toExpr closedResult (by simp)
  unfold continuationBody
  rw [values]
  exact fixed

theorem type_letcall {A : Type} (x : A) (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p : Expr) (ps : List Expr) (fp : A → FunctionParams GF ps.length)
    (b : Binder) (e : Expr) (closed : e.Closed (Binder.names [b])) (closedP : p.Closed [])
    (closedPs : ∀ path ∈ ps, path.Closed [])
    (memFn : .hasty p (functionOwnership fp) ∈ T)
    (alive : ∀ κ ∈ L.map Prod.fst, LocalLifetimeAlive (GF := GF) E L κ)
    (env : ∀ κ, ExternalCtxSat (GF := GF) (callExternal E (L.map Prod.fst) κ) L ((fp x).external κ))
    (extract : TypeCtxExtractCtx E L (callPathInputs (fp x) ps) T rest) :
    (∀ r : Value, typedBody E L C (.hasty r.toExpr (packedBox (fp x).result) :: rest)
      (Expr.substBinder b r.toExpr e)) ⊢ typedBody E L C T (letCall p ps b e) := by
  let input : Vector Value 1 → TypeCtx GF :=
    fun args => .hasty args[0].toExpr (packedBox (fp x).result) :: rest
  have closedCont : e.Closed (Binder.names (.named "_k" :: (Vector.singleton b).toList)) :=
    closed_weaken e closed (by cases b <;> simp [Binder.names, Binder.name?, List.filterMap])
  have bind := type_cont_norec E L L C T input (.named "_k") (Vector.singleton b) e
    (letCallInvoke p ps) closedCont (invoke_closed p ps closedP closedPs)
  have code : Expr.letCont (.named "_k") (Vector.singleton b).toList e (letCallInvoke p ps) =
      letCall p ps b e := rfl
  rw [code] at bind
  iintro Hbody
  iapply bind $$ [] [Hbody]
  · iintro %k
    isimp only [invoke_subst p ps closedP closedPs k]
    have inclusion (r : Value) : TypeCtxIncl E L
        (.hasty r.toExpr (packedBox (fp x).result) :: rest) (input (Vector.singleton r)) :=
      tctx_incl_perm E L (.refl _)
    iapply type_call x E L (⟨k, L, 1, input⟩ :: C) T rest p ps fp k input
      memFn alive env extract List.mem_cons_self inclusion
  · iintro %k %args
    isimp only [continuation_result_subst b e closed k args, input]
    iapply Hbody $$ %args[0]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
