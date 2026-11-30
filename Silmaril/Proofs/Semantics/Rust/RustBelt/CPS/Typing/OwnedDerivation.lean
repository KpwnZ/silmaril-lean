module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.Memcpy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Construction.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Case.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Owned.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Subtype.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Inclusion.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.OwnedDerivation
open Iris Iris.BI Lifetime

private theorem value_closed (v : Value) (scope : List String) : v.toExpr.isClosed scope = true :=
  closed_weaken _ v.closed (by simp)

private theorem value_fixed (v w : Value) (x : String) : v.toExpr.subst x w.toExpr = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed (by simp)

private theorem path_closed {scope : List String} {p : Expr} (bound : PathBound scope p) :
    p.Closed scope := by
  induction bound with
  | var bound => simp [Expr.Closed, Expr.isClosed, bound]
  | offset _ ih => simpa [Expr.Closed, Expr.isClosed] using ih

private theorem path_weaken {scope scope' : List String} {p : Expr} (bound : PathBound scope p)
    (includeScope : ∀ x ∈ scope, x ∈ scope') : PathBound scope' p := by
  induction bound with
  | var bound => exact .var (includeScope _ bound)
  | offset _ ih => exact .offset ih

private theorem paired_lookup {α β : Type} {xs : List α} {ys : List β} {i : Nat} {b : β}
    (length : xs.length = ys.length) (lookup : ys[i]? = some b) : ∃ a, xs[i]? = some a := by
  obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp lookup
  have within' : i < xs.length := by rw [length]; exact within
  exact ⟨xs[i], List.getElem?_eq_some_iff.mpr ⟨within', rfl⟩⟩

private theorem are_closed_of_members {scope : List String} {es : List Expr}
    (closed : ∀ e ∈ es, e.Closed scope) : Expr.areClosed scope es = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have head := closed e List.mem_cons_self
    have tail := ih (fun e' mem => closed e' (List.mem_cons_of_mem _ mem))
    simp [Expr.areClosed, head, tail]

section Closure

attribute [local simp] Expr.letIn Expr.isClosed Expr.areClosed Binder.names Binder.name?
  List.filterMap newExpr deleteExpr memcpyExpr sumUnitExpr sumMemcpyExpr sumPayloadPath

theorem body_closed {ret scope T e localCont} (derivation : Body ret scope T e localCont) : e.Closed scope := by
  induction derivation with
  | new _ _ ih => simpa [Expr.Closed, value_closed] using ih
  | letpath _ bound _ _ ih => simpa [Expr.Closed, path_closed bound] using ih
  | delete bound _ _ ih => simpa [Expr.Closed, bound, value_closed] using ih
  | sumUnit bound _ _ _ ih => simpa [Expr.Closed, bound] using ih
  | sumMove dstBound srcBound _ _ _ ih =>
    simpa [Expr.Closed, dstBound, srcBound, value_closed] using ih
  | move dstBound srcBound _ _ ih =>
    simpa [Expr.Closed, dstBound, srcBound, value_closed] using ih
  | @caseOwn localCont scope T rest p owner variants arms bound _ _ length _ ih =>
    simp only [Expr.Closed, Expr.isClosed, path_closed bound, Bool.true_and]
    apply are_closed_of_members
    intro e mem
    obtain ⟨⟨branch, mode⟩, member, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, arm⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨payload, lookup⟩ := paired_lookup length arm
    exact ih i payload branch mode lookup arm
  | deleteParts bound _ _ _ ih => simpa [Expr.Closed, path_closed bound, value_closed] using ih
  | productContext _ _ ih => exact ih
  | jump retBound bound _ _ => simp [Expr.Closed, retBound, bound]
  | jumpLocal bound targetBound _ => simp [Expr.Closed, bound, targetBound]
  | @letCont scope T label param slot cont next _ _ _ _ _ contIH tailIH =>
    have contClosed : cont.Closed (label :: param :: scope) :=
      closed_weaken _ contIH (fun _ mem => List.mem_cons_of_mem _ mem)
    simp [Expr.letCont, Expr.Closed, contClosed, tailIH]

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

private theorem scope_after (env : Environment) {scope : List String}
    (names : env.names.Perm scope) {e : Expr} (closed : e.Closed scope) :
    (env.close e).Closed [] := by
  apply close_body
  rw [List.append_nil]
  exact closed_weaken _ closed (fun _ mem => names.mem_iff.mpr mem)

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

private theorem close_cont (env : Environment) (label param : String) (cont : Expr)
    (fresh : ∀ x ∈ env.names, x ∉ Binder.names [.named label, .named param]) :
    env.close (.recursive (.named label) [.named param] cont) =
      .recursive (.named label) [.named param] (env.close cont) := by
  induction env generalizing cont with
  | nil => rfl
  | cons pair env ih =>
    obtain ⟨x, v⟩ := pair
    have head := fresh x List.mem_cons_self
    rw [close_cons, close_cons]
    simp only [Expr.subst, ite_eq_right head]
    exact ih _ (fun y mem => fresh y (List.mem_cons_of_mem _ mem))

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

private theorem close_offset (env : Environment) (p : Expr) (n : Int) :
    env.close (.binOp .offset p (.lit (.int n))) = .binOp .offset (env.close p) (.lit (.int n)) := by
  induction env generalizing p with
  | nil => rfl
  | cons pair env ih =>
    rcases pair with ⟨x, v⟩
    exact ih (p.subst x v.toExpr)

private theorem subst_each_map (es : List Expr) (x : String) (v : Expr) :
    Expr.substEach x v es = es.map (fun e => e.subst x v) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih]

private theorem close_case (env : Environment) (p : Expr) (es : List Expr) :
    env.close (.case (.read .na1 p) es) = .case (.read .na1 (env.close p)) (es.map env.close) := by
  induction env generalizing p es with
  | nil =>
    change Expr.case (.read .na1 p) es = .case (.read .na1 p) (es.map id)
    simp
  | cons pair env ih =>
    rcases pair with ⟨x, v⟩
    simp only [close_cons, Expr.subst, subst_each_map]
    rw [ih (p.subst x v.toExpr) (es.map (fun e => e.subst x v.toExpr)), List.map_map]
    rfl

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
    | product fields => exact (packed_product_size (interpVariants fields)).trans (interp_total_width fields)

  private theorem interp_total_width (fields : List Layout) :
      ((interpVariants (GF := GF) fields).map PackedType.size).sum = totalWidth fields := by
    cases fields with
    | nil => rfl
    | cons field fields =>
      change (field.interp (GF := GF)).size + ((interpVariants fields).map PackedType.size).sum =
        field.width + totalWidth fields
      rw [interp_width field, interp_total_width fields]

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
    (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    Context.interp (GF := GF) (env ++ [(x, v)]) T = Context.interp (GF := GF) env T := by
  unfold Context.interp
  apply List.map_congr_left
  intro a mem
  obtain ⟨p, slot⟩ := a
  have closed := scope_after env names (path_closed (pathsBound (p, slot) mem))
  have fixed := subst_eq_self_of_closed _ x v.toExpr closed (by simp)
  simp only [close_extend, fixed]

private theorem interp_extend_cons (env : Environment) (x : String) (v : Value)
    (T : OwnedDerivation.Context) (slot : Slot) (scope : List String) (names : env.names.Perm scope)
    (fresh : x ∉ scope) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    Context.interp (GF := GF) (env ++ [(x, v)]) ((.var x, slot) :: T) =
      .hasty v.toExpr slot.own :: Context.interp (GF := GF) env T := by
  change .hasty (Environment.close (env ++ [(x, v)]) (.var x)) slot.own ::
    Context.interp (GF := GF) (env ++ [(x, v)]) T = _
  rw [interp_extend env x v T scope names pathsBound]
  rw [close_extend, close_var_fresh env x (fun mem => fresh (names.mem_iff.mp mem))]
  simp [Expr.subst]

private theorem fresh_for_let (env : Environment) {scope : List String}
    (names : env.names.Perm scope) {x : String} (fresh : x ∉ scope) :
    ∀ p ∈ env.names, p ∉ Binder.names [.named x] := by
  intro p mem
  have bound := names.mem_iff.mp mem
  simpa [Binder.names, Binder.name?] using (show p ≠ x from fun eq => fresh (eq ▸ bound))

private theorem scoped_remainder {scope : List String} {T input rest : OwnedDerivation.Context}
    (take : T.Perm (input ++ rest)) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ∀ a ∈ rest, PathBound scope a.1 :=
  fun a mem => pathsBound a (take.mem_iff.mpr (List.mem_append_right input mem))

private theorem scoped_with_head {scope : List String} {p : Expr} {slot : Slot} {T : OwnedDerivation.Context}
    (bound : PathBound scope p) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ∀ a ∈ (p, slot) :: T, PathBound scope a.1 := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact bound
  · exact pathsBound a mem

private theorem forall2_mapped_of_lookup {α β α' β' : Type}
    (f : α → α') (g : β → β') (R : α' → β' → Prop) {xs : List α} {ys : List β}
    (length : xs.length = ys.length)
    (paired : ∀ (i : Nat) a b, xs[i]? = some a → ys[i]? = some b → R (f a) (g b)) :
    List.Forall₂ R (xs.map f) (ys.map g) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons b ys => simp at length
  | cons a xs ih =>
    cases ys with
    | nil => simp at length
    | cons b ys =>
      exact .cons (paired 0 a b rfl rfl) (ih (Nat.succ.inj length)
        (fun i a' b' ha hb => paired (i + 1) a' b' ha hb))

private theorem interp_variants_map (types : List Layout) :
    interpVariants (GF := GF) types = types.map (fun ty => ty.interp) := by
  induction types with
  | nil => rfl
  | cons head rest ih => exact congrArg (head.interp :: ·) ih

private theorem slot_own_ptr (slot : Slot) :
    slot.own (GF := GF) = Borrow.ownPtrOwnership slot.allocation slot.contents.width slot.contents.own := by
  cases slot with
  | whole ty => exact (Borrow.own_ptr_box ty.width ty.own).symm
  | slice n ty => rfl

theorem product_parts_interp (env : Environment) (p : Expr) (n : Nat) (fields : List Layout) (off : Nat) :
    Context.interp (GF := GF) env (productParts p n fields off) =
      hastyPtrOffsets (env.close p) (ownProductPointer n) (interpVariants fields) off := by
  induction fields generalizing off with
  | nil => rfl
  | cons field fields ih =>
    simp only [productParts, Context.interp, List.map_cons, Slot.own, Contents.width, Contents.own,
      interpVariants, hastyPtrOffsets, ownProductPointer, interp_width, productOffsetPath, close_offset] at *
    exact congrArg (_ :: ·) (ih (off + field.width))

private theorem interp_append (env : Environment) (T U : OwnedDerivation.Context) :
    Context.interp (GF := GF) env (T ++ U) = Context.interp env T ++ Context.interp env U :=
  List.map_append

private theorem interp_perm (env : Environment) {T U : OwnedDerivation.Context} (perm : T.Perm U) :
    (Context.interp (GF := GF) env T).Perm (Context.interp env U) :=
  perm.map _

private theorem product_slot_own {owner : Slot} {fields : List Layout}
    (layout : owner.contents = .initialized (.product fields)) :
    owner.own (GF := GF) = ownProductPointer owner.allocation (packedProduct (interpVariants fields)) := by
  have size := interp_width (GF := GF) (.product fields)
  rw [slot_own_ptr, layout]
  simp only [ownProductPointer, show packedProduct (interpVariants (GF := GF) fields) =
    (Layout.product fields).interp from rfl, size, Contents.width, Contents.own]

private theorem product_fields_bound {scope : List String} {p : Expr} (bound : PathBound scope p)
    (n : Nat) (fields : List Layout) (off : Nat) :
    ∀ a ∈ productParts p n fields off, PathBound scope a.1 := by
  induction fields generalizing off with
  | nil => simp [productParts]
  | cons ty fields ih =>
    exact scoped_with_head (.offset bound) (ih (off + ty.width))

private theorem extract_rest_bound {scope : List String} {p : Expr} {owner : Slot}
    {T rest : OwnedDerivation.Context} (extract : Extract p owner T rest)
    (bound : ∀ a ∈ T, PathBound scope a.1) : ∀ a ∈ rest, PathBound scope a.1 := by
  cases extract with
  | perm take => exact scoped_remainder (input := [(_, _)]) take bound
  | @splitProduct base _ product _ fields _ frame rest _ take field =>
    have baseBound : PathBound scope base :=
      bound (base, product) (take.mem_iff.mpr List.mem_cons_self)
    have partBound := scoped_remainder (input := [(p, owner)]) field
      (product_fields_bound baseBound product.allocation fields 0)
    intro a mem
    rcases List.mem_append.mp mem with mem | mem
    · exact partBound a mem
    · exact scoped_remainder (input := [(base, product)]) take bound a mem
  | mergeProduct _ _ take => exact scoped_remainder take bound

private theorem product_context_bound {scope : List String} {T U : OwnedDerivation.Context}
    (step : ProductContext T U) (bound : ∀ a ∈ T, PathBound scope a.1) :
    ∀ a ∈ U, PathBound scope a.1 := by
  cases step with
  | @split p owner fields T frame _ take =>
    have base : PathBound scope p := bound (p, owner) (take.mem_iff.mpr List.mem_cons_self)
    intro a mem
    rcases List.mem_append.mp mem with mem | mem
    · exact product_fields_bound base owner.allocation fields 0 a mem
    · exact scoped_remainder (input := [(p, owner)]) take bound a mem
  | @merge p owner fields T frame _ nonempty take =>
    have frameBound := scoped_remainder take bound
    cases fields with
    | nil => exact (nonempty rfl).elim
    | cons ty fields =>
      have first : PathBound scope (productOffsetPath p 0) :=
        bound _ (take.mem_iff.mpr List.mem_cons_self)
      cases first with
      | offset base => exact scoped_with_head base frameBound
  | @packUnit p ty T frame take =>
    have base := bound (p, .whole (.initialized ty)) (take.mem_iff.mpr List.mem_cons_self)
    exact scoped_with_head base (scoped_remainder (input := [(p, .whole (.initialized ty))]) take bound)

private theorem components_in_order (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ptr : PackedType GF → Ownership GF) (fields : List (PackedType GF)) (off : Nat) (rest : TypeCtx GF) :
    ExtractProductComponents E L p ptr fields off (hastyPtrOffsets p ptr fields off ++ rest) rest := by
  induction fields generalizing off with
  | nil => rfl
  | cons field fields ih =>
    exact ⟨_, tctx_incl_perm E L (.refl _), ih (off + field.size)⟩

private theorem components_of_perm (E : ExternalCtx) (L : LocalCtx) (p : Expr)
    (ptr : PackedType GF → Ownership GF) (fields : List (PackedType GF)) (off : Nat) (T rest : TypeCtx GF)
    (nonempty : fields ≠ []) (perm : T.Perm (hastyPtrOffsets p ptr fields off ++ rest)) :
    ExtractProductComponents E L p ptr fields off T rest := by
  cases fields with
  | nil => exact (nonempty rfl).elim
  | cons ty fields =>
    exact ⟨_, tctx_incl_perm E L perm, components_in_order E L p ptr fields (off + ty.size) rest⟩

private theorem interp_nonempty {fields : List Layout} (nonempty : fields ≠ []) :
    interpVariants (GF := GF) fields ≠ [] := by
  cases fields with
  | nil => exact (nonempty rfl).elim
  | cons => intro no; cases no

theorem extract_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {p : Expr} {owner : Slot} {T rest : OwnedDerivation.Context} (extract : Extract p owner T rest) :
    TypeCtxExtractHasty E L (env.close p) (owner.own (GF := GF)) (Context.interp env T) (Context.interp env rest) := by
  cases extract with
  | perm take => exact tctx_incl_perm E L (interp_perm env take)
  | @splitProduct base _ product _ fields _ frame rest layout take field =>
    let packed := interpVariants (GF := GF) fields
    have parts : TypeCtxExtractHasty E L (env.close p) owner.own
        (hastyPtrOffsets (env.close base) (ownProductPointer product.allocation) packed 0)
        (Context.interp env rest) := by
      rw [← product_parts_interp]
      exact tctx_incl_perm E L (interp_perm env field)
    have split := tctx_extract_split_own_prod E L (env.close base) (env.close p) product.allocation
      packed owner.own (Context.interp env frame) (Context.interp env rest) parts
    have arrange : TypeCtxExtractHasty E L (env.close base) product.own
        (Context.interp (GF := GF) env T) (Context.interp env frame) :=
      tctx_incl_perm E L (interp_perm env take)
    rw [product_slot_own layout] at arrange
    rw [interp_append]
    exact tctx_incl_trans E L arrange split
  | @mergeProduct p owner fields T rest layout nonempty take =>
    let packed := interpVariants (GF := GF) fields
    have packedNonempty : packed ≠ [] := interp_nonempty nonempty
    have perm := interp_perm (GF := GF) env take
    rw [interp_append, product_parts_interp] at perm
    have components := components_of_perm E L (env.close p) (ownProductPointer owner.allocation)
      packed 0 (Context.interp env T) (Context.interp env rest) packedNonempty perm
    rw [product_slot_own layout]
    exact tctx_extract_merge_own_prod E L (env.close p) owner.allocation packed _ _ packedNonempty components

private theorem pack_leading_unit (E : ExternalCtx) (L : LocalCtx) (env : Environment) (p : Expr) (ty : Layout) :
    TypeCtxIncl E L (Context.interp (GF := GF) env [(p, .whole (.initialized ty))])
      (Context.interp env [(p, .whole (.initialized (.product [.unit, ty])))]) := by
  let source := ty.interp (GF := GF)
  let target := (Layout.product [.unit, ty]).interp (GF := GF)
  let tail := packedProduct2 source packedUnit
  have toTail : subtype E L source tail := (prod2_unit_rightid E L source).2
  have toProduct : subtype E L tail target := (prod2_unit_leftid E L tail).2
  have sub : subtype E L source target := subtype_trans E L source tail target toTail toProduct
  let sourceBox := Shared.OwnedPointer.packedBox source
  let targetBox := Shared.OwnedPointer.packedBox target
  have boxed := Shared.OwnedPointer.box_mono E L source target sub
  have conv := subtype_tctx_incl E L (env.close p) sourceBox.own targetBox.own
    (subtype_ownership E L sourceBox targetBox boxed)
  rw [Shared.OwnedPointer.packedBox_own, Shared.OwnedPointer.packedBox_own,
    interp_width (GF := GF) ty, interp_width (GF := GF) (.product [.unit, ty])] at conv
  exact conv

theorem product_context_interp (E : ExternalCtx) (L : LocalCtx) (env : Environment)
    {T U : OwnedDerivation.Context} (step : ProductContext T U) :
    TypeCtxIncl E L (Context.interp (GF := GF) env T) (Context.interp env U) := by
  cases step with
  | @split p owner fields T frame layout take =>
    rw [interp_append, product_parts_interp]
    have perm := interp_perm (GF := GF) env take
    have arrange : TypeCtxIncl E L (Context.interp (GF := GF) env T)
        (.hasty (env.close p) (ownProductPointer owner.allocation (packedProduct (interpVariants fields))) ::
          Context.interp env frame) := by
      rw [← product_slot_own layout]
      exact tctx_incl_perm E L perm
    exact tctx_incl_trans E L arrange (tctx_incl_frame_r E L _
      (tctx_split_own_prod E L (env.close p) owner.allocation (interpVariants fields)))
  | merge layout nonempty take => exact extract_interp E L env (.mergeProduct layout nonempty take)
  | @packUnit p ty T frame take =>
    exact tctx_incl_trans E L (tctx_incl_perm E L (interp_perm env take))
      (tctx_incl_frame_r E L (Context.interp env frame) (pack_leading_unit E L env p ty))

theorem case_parts_interp (env : Environment) (p : Expr) (n : Nat)
    (variants : List Layout) (payload : Layout) (rest : OwnedDerivation.Context) :
    Context.interp (GF := GF) env (caseParts p n variants payload ++ rest) =
      ownedSumParts (env.close p) n (interpVariants variants) payload.interp (Context.interp env rest) := by
  simp only [caseParts, Context.interp, List.cons_append, List.nil_append, List.map_cons,
    ownedSumParts, Slot.own, Contents.width, Contents.own, sumPayloadPath, close_offset,
    interp_width payload, interp_max_width variants]

private theorem case_context_paths {scope : List String} {p : Expr} {owner : Slot}
    {variants : List Layout} {payload : Layout} {rest : OwnedDerivation.Context}
    (bound : PathBound scope p) (frame : ∀ a ∈ rest, PathBound scope a.1) (mode : CaseMode) :
    ∀ a ∈ caseContext p owner variants payload rest mode, PathBound scope a.1 := by
  cases mode with
  | whole => exact scoped_with_head bound frame
  | split =>
    exact scoped_with_head (.offset bound)
      (scoped_with_head (.offset bound) (scoped_with_head (.offset bound) frame))

/-- The syntactic continuation names resolve to entries in the semantic context. -/
private def ContinuationsMatch (L : LocalCtx) (ret : String) (localCont : Option (String × Slot))
    (env : Environment) (C : ContCtx GF) : Prop :=
  ∀ entry ∈ localCont.toList ++ [(ret, .whole (.initialized .unit))],
    ∃ v : Value, env.close (.var entry.1) = v.toExpr ∧ ownedEntry L entry.2 v ∈ C

private theorem continuations_extend {L : LocalCtx} {ret : String} {localCont : Option (String × Slot)}
    {env : Environment} {C : ContCtx GF} (matching : ContinuationsMatch L ret localCont env C)
    (x : String) (v : Value) : ContinuationsMatch L ret localCont (env ++ [(x, v)]) C := by
  intro entry mem
  obtain ⟨k, value, present⟩ := matching entry mem
  exact ⟨k, by rw [close_extend, value, value_fixed], present⟩

private theorem typed_under_binder (E : ExternalCtx) (L : LocalCtx) (ret : String)
    (localCont : Option (String × Slot)) (C : ContCtx GF)
    (env : Environment) (scope : List String) (x : String) (T : OwnedDerivation.Context) (slot : Slot) (next : Expr)
    (names : env.names.Perm scope) (matching : ContinuationsMatch L ret localCont env C)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1) (fresh : x ∉ scope)
    (ih : ∀ (env' : Environment), env'.names.Perm (x :: scope) → ContinuationsMatch L ret localCont env' C →
      (∀ a ∈ (.var x, slot) :: T, PathBound (x :: scope) a.1) →
      ⊢ typedBody E L C (Context.interp env' ((.var x, slot) :: T)) (env'.close next)) :
    ⊢ ∀ v : Value, typedBody E L C
      (.hasty v.toExpr slot.own :: Context.interp env T)
      (Expr.substBinder (.named x) v.toExpr (env.close next)) := by
  iintro %v
  have context : ∀ a ∈ (.var x, slot) :: T, PathBound (x :: scope) a.1 :=
    scoped_with_head (.var List.mem_cons_self)
      (fun a mem => path_weaken (pathsBound a mem) (fun _ h => List.mem_cons_of_mem _ h))
  have typed := ih (env ++ [(x, v)]) (extended_names env x v names) (continuations_extend matching x v) context
  rw [interp_extend_cons env x v T slot scope names fresh pathsBound, close_extend] at typed
  exact typed

private theorem body_typed_in {ret scope T e localCont} (derivation : Body ret scope T e localCont)
    (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF) (env : Environment) (names : env.names.Perm scope)
    (matching : ContinuationsMatch L ret localCont env C) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ⊢ typedBody E L C (Context.interp env T) (env.close e) := by
  induction derivation generalizing env C with
  | @new localCont scope T x n next fresh tail ih =>
    rw [close_let env _ _ _ (fresh_for_let env names fresh), close_new]
    iapply type_new E L C (Context.interp (GF := GF) env T) (.named x) (n : Int)
      (env.close next) (close_for_binder env x names (body_closed tail)) (Int.natCast_nonneg n)
    have width : (n : Int).toNat = n := Int.toNat_natCast n
    isimp only [width]
    exact typed_under_binder E L ret localCont C env scope x T (.whole (.uninit n)) next names matching pathsBound fresh (ih C)
  | @letpath localCont scope T rest x p slot next fresh _ take tail ih =>
    rw [close_let env _ _ _ (fresh_for_let env names fresh)]
    let p' := env.close p
    let own := slot.own (GF := GF)
    have extract : TypeCtxExtractHasty E L p' own (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest) :=
      extract_interp E L env take
    iapply type_letpath E L C (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest) p' own
      (.named x) (env.close next) (close_for_binder env x names (body_closed tail)) extract
    exact typed_under_binder E L ret localCont C env scope x rest slot next names matching
      (extract_rest_bound take pathsBound) fresh (ih C)
  | @delete localCont scope T rest p ty next _ take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_delete]
    let rest' := Context.interp (GF := GF) env rest
    let place := env.close (.var p)
    have extract := extract_interp (GF := GF) E L env take
    change TypeCtxExtractHasty E L place (boxOwnership ty.width ty.own)
      (Context.interp (GF := GF) env T) rest' at extract
    iapply typed_body_tctx_incl E L C extract
    iapply type_delete E L C _ rest' ty.width ty.own (sized ty) place (env.close next)
      (scope_after env names (body_closed tail)) (.refl _)
    exact ih C env names matching (extract_rest_bound take pathsBound)
  | @sumUnit localCont scope T rest p variants next tag bound lookup take tail ih =>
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
    iapply type_sum_unit E L C (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest)
      (tag : Int) types before after (env.close (.var p)) (env.close next)
      (scope_after env names (body_closed tail)) (Int.natCast_nonneg tag) sumTy rfl takeDst lookup' write
    exact ih C env names matching (scoped_with_head (.var bound)
      (scoped_remainder (input := [(.var p, .whole (.uninit width))]) take pathsBound))
  | @sumMove localCont scope T rest dst src payload variants next tag dstBound srcBound lookup take tail ih =>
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
    iapply type_sum_memcpy E L C (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest)
      (tag : Int) types payloadTy dstIn dstOut srcIn srcOut (env.close (.var dst)) (env.close (.var src))
      (env.close next) (payload.width : Int) (scope_after env names (body_closed tail))
      (Int.natCast_nonneg tag) sumTy rfl takeBoth lookup' write read (congrArg Int.ofNat payloadEq)
    exact ih C env names matching (scoped_with_head (.var dstBound) (scoped_with_head (.var srcBound)
      (scoped_remainder (input := [(.var dst, .whole (.uninit width)), (.var src, .whole (.initialized payload))]) take pathsBound)))
  | @move localCont scope T rest dst src ty next dstBound srcBound take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_copy]
    let own := ty.own (GF := GF)
    let empty := boxOwnership ty.width (uninitOwnership (GF := GF) ty.width)
    let full := boxOwnership ty.width own
    iapply type_memcpy_extract E L C (Context.interp (GF := GF) env T) (Context.interp (GF := GF) env rest)
      ty.width own empty full full empty (sized ty)
      (write_box E L ty.width (uninitOwnership ty.width) own (uninit_ownership_has_size ty.width) (sized ty))
      (read_box_move E L ty.width own (sized ty)) (ty.width : Int) rfl
      (env.close (.var dst)) (env.close (.var src)) (env.close next)
      (scope_after env names (body_closed tail)) (tctx_extract_ctx_perm E L (take.map _))
    exact ih C env names matching (scoped_with_head (.var dstBound) (scoped_with_head (.var srcBound)
      (scoped_remainder (input := [(.var dst, .whole (.uninit ty.width)), (.var src, .whole ty)]) take pathsBound)))
  | @caseOwn localCont scope T rest p owner variants arms bound sum take length _ ih =>
    rw [close_case, List.map_map]
    let types := interpVariants (GF := GF) variants
    let rest' := Context.interp (GF := GF) env rest
    let sumOwn := Borrow.ownPtrOwnership owner.allocation (packedSum types).size (packedSum types).own
    have sizeEq : (packedSum types).size = (Layout.sum variants).width := interp_width (.sum variants)
    have ownEq : owner.own (GF := GF) = sumOwn := by
      rw [slot_own_ptr, sum, show sumOwn = Borrow.ownPtrOwnership owner.allocation
        (packedSum types).size (packedSum types).own from rfl, sizeEq]
      rfl
    have extract : TypeCtxExtractHasty E L (env.close p) sumOwn (Context.interp (GF := GF) env T) rest' := by
      rw [← ownEq]
      exact extract_interp E L env take
    let accepts : PackedType GF → Expr → Prop := fun ty e =>
      (⊢ typedBody E L C (ownedSumParts (env.close p) owner.allocation types ty rest') e) ∨
      (⊢ typedBody E L C (.hasty (env.close p) sumOwn :: rest') e)
    have checked : List.Forall₂ accepts (variants.map (fun ty => ty.interp))
        (arms.map (env.close ∘ Prod.fst)) := by
      apply forall2_mapped_of_lookup _ _ _ length
      rintro i payload ⟨e, mode⟩ lookup arm
      have restBound := extract_rest_bound take pathsBound
      have branch := ih i payload e mode lookup arm C env names matching
        (case_context_paths bound restBound mode)
      cases mode with
      | split =>
        change ⊢ typedBody E L C (Context.interp (GF := GF) env
          (caseParts p owner.allocation variants payload ++ rest)) (env.close e) at branch
        rw [case_parts_interp] at branch
        exact Or.inl branch
      | whole =>
        change ⊢ typedBody E L C (.hasty (env.close p) owner.own :: rest') (env.close e) at branch
        rw [ownEq] at branch
        exact Or.inr branch
    rw [← interp_variants_map] at checked
    exact type_case_own E L C _ rest' (env.close p) owner.allocation types _ extract checked
  | @deleteParts localCont scope T rest p variants payload next _ variant take tail ih =>
    rw [close_let env .anon _ _ (by simp [Binder.names, Binder.name?]), close_delete]
    let types := interpVariants (GF := GF) variants
    let width := (Layout.sum variants).width
    let rest' := Context.interp (GF := GF) env rest
    have sizeEq : (packedSum types).size = width := interp_width (.sum variants)
    obtain ⟨i, lookup⟩ := List.mem_iff_getElem?.mp variant
    have fits := sum_payload_fits types i payload.interp (interp_variant lookup)
    have rejoin := owned_sum_parts_rejoin_uninit E L (env.close p) width types payload.interp fits rest'
    rw [← case_parts_interp env p width variants payload rest, sizeEq, Borrow.own_ptr_box] at rejoin
    have perm : TypeCtxIncl E L (Context.interp (GF := GF) env T)
        (Context.interp (GF := GF) env (caseParts p width variants payload ++ rest)) :=
      tctx_incl_perm E L (take.map _)
    iapply typed_body_tctx_incl E L C (tctx_incl_trans E L perm rejoin)
    iapply type_delete E L C _ rest' width (uninitOwnership width) (uninit_ownership_has_size width)
      (env.close p) (env.close next) (scope_after env names (body_closed tail)) (.refl _)
    exact ih C env names matching (scoped_remainder (input := caseParts p width variants payload) take pathsBound)
  | @productContext localCont scope T U e step _ ih =>
    iapply typed_body_tctx_incl E L C (product_context_interp E L env step)
    exact ih C env names matching (product_context_bound step pathsBound)
  | @jump localCont scope T p ty _ bound unit take =>
    obtain ⟨arg, argValue⟩ := close_var_value env p (names.mem_iff.mpr bound)
    have unitBox : boxOwnership ty.width (ty.own (GF := GF)) = boxOwnership 0 unitOwnership := by
      rcases unit with rfl | rfl
      · rfl
      · have own : uninitOwnership (GF := GF) 0 = unitOwnership := by
          funext tid vs
          have len : (vs.length = 0) = (vs = []) := propext List.length_eq_zero_iff
          simp only [uninitOwnership, unitOwnership, len]
        exact congrArg (boxOwnership 0) own
    obtain ⟨k, retValue, present⟩ := matching (ret, .whole (.initialized .unit)) (by simp)
    rw [close_jump, retValue, argValue]
    let target : ContCtxEntry GF := returnEntry (GF := GF) L k
    let args : Vector Value target.arity := #v[arg]
    have perm : (Context.interp (GF := GF) env T).Perm (target.inputs args) := by
      have interp := take.map (fun (p, slot) => TypeCtxEntry.hasty (env.close p) (slot.own (GF := GF)))
      change (Context.interp (GF := GF) env T).Perm
        [.hasty (env.close (.var p)) (boxOwnership ty.width ty.own)] at interp
      rw [argValue, unitBox] at interp
      exact interp
    iapply typed_body_tctx_incl E L C (tctx_incl_perm E L perm)
    exact typed_body_jump E C target args present
  | @letCont scope T label param slot cont next labelFresh paramFresh _ contDeriv nextDeriv contIH nextIH =>
    rw [Expr.letCont, close_let env _ _ _ (fresh_for_let env names labelFresh)]
    rw [close_cont env label param cont (by
      intro x mem
      have xScope := names.mem_iff.mp mem
      simp [Binder.names, Binder.name?, show x ≠ label from fun eq => labelFresh (eq ▸ xScope),
        show x ≠ param from fun eq => paramFresh (eq ▸ xScope)])]
    have closedParam := close_for_binder env param names (body_closed contDeriv)
    have closedCont : (env.close cont).Closed (Binder.names [.named label, .named param]) :=
      closed_weaken _ closedParam (by simp [Binder.names, Binder.name?])
    have closedNext := close_for_binder env label names (body_closed nextDeriv)
    let inputs : Vector Value 1 → TypeCtx GF := fun args => [.hasty args[0].toExpr slot.own]
    change ⊢ typedBody E L C (Context.interp env T)
      (Expr.letCont (.named label) #v[Binder.named param].toList (env.close cont) (env.close next))
    iapply type_cont_norec E L L C (Context.interp env T) inputs (.named label) #v[.named param]
      (env.close cont) (env.close next) closedCont closedNext $$ [] []
    · iintro %k
      have provides : ContinuationsMatch L ret (some (label, slot)) (env ++ [(label, k)])
          (ownedEntry L slot k :: C) := by
        intro entry mem
        rcases List.mem_cons.mp mem with rfl | mem
        · have fresh : label ∉ env.names := fun mem => labelFresh (names.mem_iff.mp mem)
          exact ⟨k, by rw [close_extend, close_var_fresh env label fresh]; simp [Expr.subst], List.mem_cons_self⟩
        · obtain ⟨v, value, present⟩ := continuations_extend matching label k entry mem
          exact ⟨v, value, List.mem_cons_of_mem _ present⟩
      have typed := nextIH (ownedEntry L slot k :: C) (env ++ [(label, k)])
        (extended_names env label k names) provides
        (fun a mem => path_weaken (pathsBound a mem) (fun _ h => List.mem_cons_of_mem _ h))
      rw [interp_extend env label k T scope names pathsBound, close_extend] at typed
      exact typed
    · iintro %k %args
      let v := args[0]
      have single : args = #v[v] := Vector.ext (fun i hi => by
        have zero : i = 0 := by omega
        subst i
        rfl)
      have instantiate : continuationBody (.named label) #v[.named param] (env.close cont) k args =
          (env.close cont).subst param v.toExpr := by
        rw [single]
        change ((env.close cont).subst param v.toExpr).subst label k.toExpr = _
        have closed : ((env.close cont).subst param v.toExpr).Closed [] :=
          closed_subst _ _ _ v.closed closedParam
        exact subst_eq_self_of_closed _ _ _ closed (by simp)
      have typed := contIH C (env ++ [(param, v)]) (extended_names env param v names)
        (continuations_extend matching param v)
        (scoped_with_head (.var List.mem_cons_self) (by simp))
      rw [interp_extend_cons env param v [] slot scope names paramFresh (by simp), close_extend] at typed
      isimp only [instantiate]
      exact typed
  | @jumpLocal scope T label p slot bound _ take =>
    obtain ⟨k, targetValue, present⟩ := matching (label, slot) (by simp)
    obtain ⟨arg, argValue⟩ := close_var_value env p (names.mem_iff.mpr bound)
    rw [close_jump, targetValue, argValue]
    let target : ContCtxEntry GF := ownedEntry L slot k
    let args : Vector Value target.arity := #v[arg]
    have extract := extract_interp (GF := GF) E L env take
    rw [argValue] at extract
    iapply typed_body_tctx_incl E L C extract
    exact typed_body_jump E C target args present

theorem body_typed {ret scope T e} (derivation : Body ret scope T e) (E : ExternalCtx) (L : LocalCtx)
    (k : Value) (env : Environment) (names : env.names.Perm scope)
    (retValue : env.close (.var ret) = k.toExpr) (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ⊢ typedBody E L [returnEntry (GF := GF) L k] (Context.interp env T) (env.close e) := by
  apply body_typed_in derivation E L _ env names _ pathsBound
  intro entry mem
  have eq : entry = (ret, .whole (.initialized .unit)) := by simpa using mem
  subst entry
  exact ⟨k, retValue, List.mem_cons_self⟩

theorem main_typed {ret : String} {e : Expr} (derivation : Body ret [ret] [] e) :
    TypedVal (GF := GF) (.recursive .anon [.named ret] e (body_closed derivation)) mainType := by
  apply typed_val_nullary (A := Unit) (fun _ _ => []) (fun _ => 0) (fun _ => unitOwnership)
  intro _ κ k
  have bound : Environment.close [(ret, k)] (.var ret) = k.toExpr := by
    simp [Environment.close, Expr.subst]
  exact body_typed derivation [] [(κ, [])] k [(ret, k)] (.refl _) bound (by simp)

end Interpretation

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
