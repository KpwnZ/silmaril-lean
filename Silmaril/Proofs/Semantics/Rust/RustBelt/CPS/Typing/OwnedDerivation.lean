module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.OwnedDerivation
open Iris Iris.BI Lifetime

private theorem value_closed (v : Value) (scope : List String) : v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (by simp)

private theorem value_fixed (v w : Value) (x : String) : v.toExpr.subst x w.toExpr = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

section Closure

attribute [local simp] Expr.letIn Expr.isClosed Expr.areClosed Binder.names Binder.name?
  List.filterMap newExpr deleteExpr memcpyExpr sumUnitExpr sumMemcpyExpr sumPayloadPath

theorem body_closed {ret scope T e} (derivation : Body ret scope T e) : e.Closed scope := by
  induction derivation with
  | new _ _ ih => simpa [Expr.Closed, value_closed] using ih
  | letpath _ bound _ _ ih => simpa [Expr.Closed, bound] using ih
  | delete bound _ _ ih => simpa [Expr.Closed, bound, value_closed] using ih
  | sumUnit bound _ _ _ ih => simpa [Expr.Closed, bound] using ih
  | sumMove dstBound srcBound _ _ _ ih =>
    simpa [Expr.Closed, dstBound, srcBound, value_closed] using ih
  | move dstBound srcBound _ _ ih =>
    simpa [Expr.Closed, dstBound, srcBound, value_closed] using ih
  | jump retBound bound _ _ => simp [Expr.Closed, retBound, bound]

end Closure

private theorem close_cons (x : String) (v : Value) (env : Environment) (e : Expr) :
    Environment.close ((x, v) :: env) e = env.close (e.subst x v.toExpr) := rfl

private theorem close_extend (env : Environment) (x : String) (v : Value) (e : Expr) :
    Environment.close (env ++ [(x, v)]) e = (env.close e).subst x v.toExpr := by
  simp [Environment.close, List.foldl_append]

private theorem close_value (env : Environment) (v : Value) : env.close v.toExpr = v.toExpr := by
  induction env with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, w⟩ := pair
    rw [close_cons, value_fixed, ih]

private theorem close_var_fresh (env : Environment) (p : String) (fresh : p ∉ env.names) :
    env.close (.var p) = .var p := by
  induction env with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    change p ∉ x :: Environment.names env at fresh
    rw [List.mem_cons, not_or] at fresh
    rw [close_cons]
    simpa only [Expr.subst, ite_eq_right fresh.1] using ih fresh.2

private theorem close_var_value (env : Environment) (p : String) (bound : p ∈ env.names) :
    ∃ v : Value, env.close (.var p) = v.toExpr := by
  induction env with
  | nil => simp [Environment.names] at bound
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    change p ∈ x :: Environment.names env at bound
    rw [List.mem_cons] at bound
    rw [close_cons, Expr.subst]
    rcases bound with rfl | bound
    · exact ⟨v, by simpa using close_value env v⟩
    · split
      · exact ⟨v, close_value env v⟩
      · exact ih bound

private theorem close_body (env : Environment) (extra : List String) (e : Expr)
    (closed : e.Closed (env.names ++ extra)) : (env.close e).Closed extra := by
  induction env generalizing e with
  | nil => exact closed
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    rw [close_cons]
    apply ih
    exact closed_subst _ _ _ (value_closed v _) closed

private theorem extended_names (env : Environment) (x : String) (v : Value)
    {scope : List String} (names : env.names.Perm scope) :
    (Environment.names (env ++ [(x, v)])).Perm (x :: scope) := by
  rw [Environment.names, List.map_append]
  exact (names.append_right [x]).trans List.perm_append_comm

private theorem close_for_binder (env : Environment) (x : String) {scope : List String}
    (names : env.names.Perm scope) {e : Expr} (closed : e.Closed (x :: scope)) :
    (env.close e).Closed [x] := by
  apply close_body
  apply closed_weaken _ closed
  intro p mem
  rcases List.mem_cons.mp mem with rfl | mem
  · simp
  · exact List.mem_append_left _ (names.mem_iff.mpr mem)

section Substitution

attribute [local simp] Expr.letIn Expr.subst Expr.substEach Binder.names Binder.name?
  List.filterMap newExpr deleteExpr memcpyExpr sumUnitExpr sumMemcpyExpr sumPayloadPath value_fixed

private theorem close_let (env : Environment) (b : Binder) (rhs body : Expr)
    (fresh : ∀ x ∈ env.names, x ∉ Binder.names [b]) :
    env.close (.letIn b rhs body) = .letIn b (env.close rhs) (env.close body) := by
  induction env generalizing rhs body with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    have h : x ∉ Binder.names [.anon, b] := fresh x List.mem_cons_self
    have tail : ∀ y ∈ Environment.names env, y ∉ Binder.names [b] :=
      fun y mem => fresh y (List.mem_cons_of_mem _ mem)
    have step : (Expr.letIn b rhs body).subst x v.toExpr =
        .letIn b (rhs.subst x v.toExpr) (body.subst x v.toExpr) := by
      simp only [Expr.letIn, Expr.subst, Expr.substEach, ite_eq_right h]
    rw [close_cons, close_cons, close_cons, step]
    exact ih _ _ tail

private theorem close_new (env : Environment) (n : Int) :
    env.close (newExpr n) = newExpr n := by
  induction env with
  | nil => rfl
  | cons pair env ih => rcases pair with ⟨x, v⟩; simpa [close_cons] using ih

private theorem close_delete (env : Environment) (n : Int) (p : Expr) :
    env.close (deleteExpr n p) = deleteExpr n (env.close p) := by
  induction env generalizing p with
  | nil => rfl
  | cons pair env ih => rcases pair with ⟨x, v⟩; simpa [close_cons] using ih (p.subst x v.toExpr)

private theorem close_copy (env : Environment) (n : Int) (dst src : Expr) :
    env.close (memcpyExpr dst (.lit (.int n)) src) =
      memcpyExpr (env.close dst) (.lit (.int n)) (env.close src) := by
  induction env generalizing dst src with
  | nil => rfl
  | cons pair env ih =>
    rcases pair with ⟨x, v⟩
    simpa [close_cons] using ih (dst.subst x v.toExpr) (src.subst x v.toExpr)

private theorem close_sum_unit (env : Environment) (tag : Int) (p : Expr) :
    env.close (sumUnitExpr tag p) = sumUnitExpr tag (env.close p) := by
  induction env generalizing p with
  | nil => rfl
  | cons pair env ih => rcases pair with ⟨x, v⟩; simpa [close_cons] using ih (p.subst x v.toExpr)

private theorem close_sum_move (env : Environment) (tag n : Int) (dst src : Expr) :
    env.close (sumMemcpyExpr tag n dst src) =
      sumMemcpyExpr tag n (env.close dst) (env.close src) := by
  induction env generalizing dst src with
  | nil => rfl
  | cons pair env ih =>
    rcases pair with ⟨x, v⟩
    simpa [close_cons] using ih (dst.subst x v.toExpr) (src.subst x v.toExpr)

private theorem close_jump (env : Environment) (fn arg : Expr) :
    env.close (.app fn [arg]) = .app (env.close fn) [env.close arg] := by
  induction env generalizing fn arg with
  | nil => rfl
  | cons pair env ih =>
    rcases pair with ⟨x, v⟩
    exact ih (fn.subst x v.toExpr) (arg.subst x v.toExpr)

end Substitution

section Interpretation

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

mutual
  private theorem interp_width (ty : Layout) : (ty.interp (GF := GF)).size = ty.width := by
    cases ty with
    | unit => rfl
    | sum variants => exact congrArg (1 + ·) (interp_max_width variants)

  private theorem interp_max_width (types : List Layout) :
      sumPayloadSize (interpVariants (GF := GF) types) = maxWidth types := by
    cases types with
    | nil => rfl
    | cons head tail =>
      change max (head.interp (GF := GF)).size (sumPayloadSize (interpVariants tail)) =
        max head.width (maxWidth tail)
      rw [interp_width head, interp_max_width tail]
end

private theorem interp_variant {types : List Layout} {tag : Nat} {ty : Layout}
    (lookup : types[tag]? = some ty) :
    (interpVariants (GF := GF) types)[tag]? = some ty.interp := by
  induction types generalizing tag with
  | nil => simp at lookup
  | cons head rest ih =>
    cases tag with
    | zero => cases Option.some.inj lookup; rfl
    | succ tag => exact ih lookup

private theorem sized (ty : Contents) : OwnershipHasSize (ty.own (GF := GF)) ty.width := by
  cases ty with
  | uninit n => exact uninit_ownership_has_size n
  | initialized ty =>
    change OwnershipHasSize (ty.interp (GF := GF)).own ty.width
    rw [← interp_width (GF := GF) ty]
    exact ty.interp.property.2.1

private theorem interp_extend (env : Environment) (x : String) (v : Value)
    (T : OwnedDerivation.Context) (scope : List String) (names : env.names.Perm scope)
    (pathsBound : ∀ a ∈ T, a.1 ∈ scope) :
    Context.interp (GF := GF) (env ++ [(x, v)]) T = Context.interp (GF := GF) env T := by
  unfold Context.interp
  apply List.map_congr_left
  intro a mem
  obtain ⟨p, ty⟩ := a
  obtain ⟨w, path⟩ := close_var_value env p (names.mem_iff.mpr (pathsBound (p, ty) mem))
  simp only [close_extend, path, value_fixed]

private theorem interp_extend_cons (env : Environment) (x : String) (v : Value)
    (T : OwnedDerivation.Context) (ty : Contents) (scope : List String) (names : env.names.Perm scope)
    (fresh : x ∉ scope) (pathsBound : ∀ a ∈ T, a.1 ∈ scope) :
    Context.interp (GF := GF) (env ++ [(x, v)]) ((x, ty) :: T) =
      .hasty v.toExpr (boxOwnership ty.width ty.own) :: Context.interp (GF := GF) env T := by
  change .hasty (Environment.close (env ++ [(x, v)]) (.var x)) (boxOwnership ty.width ty.own) ::
    Context.interp (GF := GF) (env ++ [(x, v)]) T = _
  rw [interp_extend env x v T scope names pathsBound]
  rw [close_extend, close_var_fresh env x (fun mem => fresh (names.mem_iff.mp mem))]
  simp [Expr.subst]

private theorem scope_after (env : Environment) {scope : List String}
    (names : env.names.Perm scope) {e : Expr} (closed : e.Closed scope) :
    (env.close e).Closed [] := by
  apply close_body
  rw [List.append_nil]
  exact closed_weaken _ closed (fun _ mem => names.mem_iff.mpr mem)

private theorem fresh_for_let (env : Environment) {scope : List String}
    (names : env.names.Perm scope) {x : String} (fresh : x ∉ scope) :
    ∀ p ∈ env.names, p ∉ Binder.names [.named x] := by
  intro p mem
  have bound := names.mem_iff.mp mem
  simpa [Binder.names, Binder.name?] using (show p ≠ x from fun eq => fresh (eq ▸ bound))

private theorem scoped_remainder {scope : List String} {T input rest : OwnedDerivation.Context}
    (take : T.Perm (input ++ rest)) (pathsBound : ∀ a ∈ T, a.1 ∈ scope) :
    ∀ a ∈ rest, a.1 ∈ scope :=
  fun a mem => pathsBound a (take.mem_iff.mpr (List.mem_append_right input mem))

private theorem scoped_with_head {scope : List String} {p : String} {ty : Contents} {T : OwnedDerivation.Context}
    (bound : p ∈ scope) (pathsBound : ∀ a ∈ T, a.1 ∈ scope) :
    ∀ a ∈ (p, ty) :: T, a.1 ∈ scope := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact bound
  · exact pathsBound a mem

private theorem typed_under_binder (E : ExternalCtx) (L : LocalCtx) (ret : String) (k : Value)
    (env : Environment) (scope : List String) (x : String) (T : OwnedDerivation.Context) (ty : Contents) (next : Expr)
    (names : env.names.Perm scope) (retValue : env.close (.var ret) = k.toExpr)
    (pathsBound : ∀ a ∈ T, a.1 ∈ scope) (fresh : x ∉ scope)
    (ih : ∀ env' : Environment, env'.names.Perm (x :: scope) → env'.close (.var ret) = k.toExpr →
      (∀ a ∈ (x, ty) :: T, a.1 ∈ x :: scope) →
      ⊢ typedBody E L [returnEntry (GF := GF) L k] (Context.interp (GF := GF) env' ((x, ty) :: T)) (env'.close next)) :
    ⊢ ∀ v : Value, typedBody E L [returnEntry (GF := GF) L k]
      (.hasty v.toExpr (boxOwnership ty.width ty.own) :: Context.interp (GF := GF) env T)
      (Expr.substBinder (.named x) v.toExpr (env.close next)) := by
  iintro %v
  have keepRet : Environment.close (env ++ [(x, v)]) (.var ret) = k.toExpr := by
    rw [close_extend, retValue, value_fixed]
  have context : ∀ a ∈ (x, ty) :: T, a.1 ∈ x :: scope :=
    scoped_with_head List.mem_cons_self (fun a mem => List.mem_cons_of_mem _ (pathsBound a mem))
  have typed := ih (env ++ [(x, v)]) (extended_names env x v names) keepRet context
  rw [interp_extend_cons env x v T ty scope names fresh pathsBound, close_extend] at typed
  exact typed

theorem body_typed {ret scope T e} (derivation : Body ret scope T e) (E : ExternalCtx) (L : LocalCtx)
    (k : Value) (env : Environment) (names : env.names.Perm scope)
    (retValue : env.close (.var ret) = k.toExpr) (pathsBound : ∀ a ∈ T, a.1 ∈ scope) :
    ⊢ typedBody E L [returnEntry (GF := GF) L k] (Context.interp (GF := GF) env T) (env.close e) := by
  induction derivation generalizing env with
  | @new scope T x n next fresh tail ih =>
    rw [close_let env _ _ _ (fresh_for_let env names fresh), close_new]
    iapply type_new E L [returnEntry (GF := GF) L k] (Context.interp (GF := GF) env T) (.named x) (n : Int)
      (env.close next) (close_for_binder env x names (body_closed tail)) (Int.natCast_nonneg n)
    have width : (n : Int).toNat = n := Int.toNat_natCast n
    isimp only [width]
    exact typed_under_binder E L ret k env scope x T (.uninit n) next names retValue pathsBound fresh ih
  | @letpath scope T rest x p ty next fresh _ take tail ih =>
    rw [close_let env _ _ _ (fresh_for_let env names fresh)]
    let p' := env.close (.var p)
    let own := boxOwnership ty.width (ty.own (GF := GF))
    have extract : TypeCtxExtractHasty E L p' own (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest) :=
      tctx_incl_perm E L (take.map _)
    iapply type_letpath E L [returnEntry (GF := GF) L k] (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest) p' own
      (.named x) (env.close next) (close_for_binder env x names (body_closed tail)) extract
    exact typed_under_binder E L ret k env scope x rest ty next names retValue
      (scoped_remainder (input := [(p, ty)]) take pathsBound) fresh ih
  | @delete scope T rest p ty next _ take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_delete]
    iapply type_delete E L [returnEntry (GF := GF) L k] (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest)
      ty.width ty.own (sized ty) (env.close (.var p)) (env.close next)
      (scope_after env names (body_closed tail)) (take.map _)
    exact ih env names retValue (scoped_remainder (input := [(p, ty)]) take pathsBound)
  | @sumUnit scope T rest p variants next tag bound lookup take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_sum_unit]
    let types := interpVariants (GF := GF) variants
    let sumTy := packedSum types
    let width := (Layout.sum variants).width
    let before := boxOwnership width (uninitOwnership (GF := GF) width)
    let after := boxOwnership width sumTy.own
    have sizeEq : sumTy.size = width := interp_width (.sum variants)
    have tagNat : (tag : Int).toNat = tag := Int.toNat_natCast tag
    have sumSized : OwnershipHasSize sumTy.own width := sized (.initialized (.sum variants))
    have write : ⊢ typedWrite E L before sumTy.size sumTy.own after := by
      rw [sizeEq]
      exact write_box E L width (uninitOwnership width) sumTy.own (uninit_ownership_has_size width) sumSized
    have takeDst : TypeCtxExtractHasty E L (env.close (.var p)) before
        (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest) :=
      tctx_incl_perm E L (take.map _)
    have lookup' : types[(tag : Int).toNat]? = some packedUnit := by
      rw [tagNat]
      exact interp_variant lookup
    iapply type_sum_unit E L [returnEntry (GF := GF) L k] (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest)
      (tag : Int) types before after (env.close (.var p)) (env.close next)
      (scope_after env names (body_closed tail)) (Int.natCast_nonneg tag) sumTy rfl takeDst lookup' write
    exact ih env names retValue (scoped_with_head bound
      (scoped_remainder (input := [(p, .uninit width)]) take pathsBound))
  | @sumMove scope T rest dst src payload variants next tag dstBound srcBound lookup take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_sum_move]
    let types := interpVariants (GF := GF) variants
    let sumTy := packedSum types
    let width := (Layout.sum variants).width
    let payloadTy := payload.interp (GF := GF)
    let dstIn := boxOwnership width (uninitOwnership (GF := GF) width)
    let dstOut := boxOwnership width sumTy.own
    let srcIn := boxOwnership payload.width payloadTy.own
    let srcOut := boxOwnership payload.width (uninitOwnership (GF := GF) payload.width)
    have sizeEq : sumTy.size = width := interp_width (.sum variants)
    have payloadEq : payloadTy.size = payload.width := interp_width payload
    have tagNat : (tag : Int).toNat = tag := Int.toNat_natCast tag
    have sumSized : OwnershipHasSize sumTy.own width := sized (.initialized (.sum variants))
    have payloadSized : OwnershipHasSize payloadTy.own payload.width := sized (.initialized payload)
    have write : ⊢ typedWrite E L dstIn sumTy.size sumTy.own dstOut := by
      rw [sizeEq]
      exact write_box E L width (uninitOwnership width) sumTy.own (uninit_ownership_has_size width) sumSized
    have read := read_box_move E L payload.width payloadTy.own payloadSized
    have takeBoth : TypeCtxExtractCtx E L [.hasty (env.close (.var dst)) dstIn, .hasty (env.close (.var src)) srcIn]
        (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest) :=
      tctx_extract_ctx_perm E L (take.map _)
    have lookup' : types[(tag : Int).toNat]? = some payloadTy := by
      rw [tagNat]
      exact interp_variant lookup
    iapply type_sum_memcpy E L [returnEntry (GF := GF) L k] (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest)
      (tag : Int) types payloadTy dstIn dstOut srcIn srcOut (env.close (.var dst)) (env.close (.var src))
      (env.close next) (payload.width : Int) (scope_after env names (body_closed tail))
      (Int.natCast_nonneg tag) sumTy rfl takeBoth lookup' write read (congrArg Int.ofNat payloadEq)
    exact ih env names retValue (scoped_with_head dstBound (scoped_with_head srcBound
      (scoped_remainder (input := [(dst, .uninit width), (src, .initialized payload)]) take pathsBound)))
  | @move scope T rest dst src ty next dstBound srcBound take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_copy]
    let own := ty.own (GF := GF)
    let empty := boxOwnership ty.width (uninitOwnership (GF := GF) ty.width)
    let full := boxOwnership ty.width own
    iapply type_memcpy_extract E L [returnEntry (GF := GF) L k] (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest)
      ty.width own empty full full empty (sized ty)
      (write_box E L ty.width (uninitOwnership ty.width) own (uninit_ownership_has_size ty.width) (sized ty))
      (read_box_move E L ty.width own (sized ty)) (ty.width : Int) rfl
      (env.close (.var dst)) (env.close (.var src)) (env.close next)
      (scope_after env names (body_closed tail)) (tctx_extract_ctx_perm E L (take.map _))
    exact ih env names retValue (scoped_with_head dstBound (scoped_with_head srcBound
      (scoped_remainder (input := [(dst, .uninit ty.width), (src, ty)]) take pathsBound)))
  | @jump scope T p ty _ bound unit take =>
    obtain ⟨arg, argValue⟩ := close_var_value env p (names.mem_iff.mpr bound)
    have unitBox : boxOwnership ty.width (ty.own (GF := GF)) = boxOwnership 0 unitOwnership := by
      rcases unit with rfl | rfl
      · rfl
      · have own : uninitOwnership (GF := GF) 0 = unitOwnership := by
          funext tid vs
          have len : (vs.length = 0) = (vs = []) := propext List.length_eq_zero_iff
          simp only [uninitOwnership, unitOwnership, len]
        exact congrArg (boxOwnership 0) own
    rw [close_jump, retValue, argValue]
    let target : ContCtxEntry GF := returnEntry (GF := GF) L k
    let args : Vector Value target.arity := #v[arg]
    have perm : (Context.interp (GF := GF) env T).Perm (target.inputs args) := by
      have interp := take.map (fun (p, ty) =>
        TypeCtxEntry.hasty (env.close (.var p)) (boxOwnership ty.width (ty.own (GF := GF))))
      change (Context.interp (GF := GF) env T).Perm
        [.hasty (env.close (.var p)) (boxOwnership ty.width ty.own)] at interp
      rw [argValue, unitBox] at interp
      exact interp
    iapply typed_body_tctx_incl E L [target] (tctx_incl_perm E L perm)
    exact typed_body_jump E [target] target args List.mem_cons_self

theorem main_typed {ret : String} {e : Expr} (derivation : Body ret [ret] [] e) :
    TypedVal (GF := GF) (.recursive .anon [.named ret] e (body_closed derivation)) mainType := by
  apply typed_val_nullary (A := Unit) (fun _ _ => []) (fun _ => 0) (fun _ => unitOwnership)
  intro _ κ k
  have bound : Environment.close [(ret, k)] (.var ret) = k.toExpr := by
    simp [Environment.close, Expr.subst]
  exact body_typed derivation [] [(κ, [])] k [(ret, k)] (.refl _) bound (by simp)

end Interpretation

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
