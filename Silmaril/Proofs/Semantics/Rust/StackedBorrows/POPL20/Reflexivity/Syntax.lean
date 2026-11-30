module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Defs
public import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity.Resources

public section

namespace Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity

open Silmaril.Semantics.Rust.StackedBorrows.POPL20
open Iris Iris.ORA
open scoped Silmaril.Semantics.Rust.StackedBorrows.POPL20.Res

@[expose] def PublicPointer (r : Res) : Tag → Prop
  | .untagged => True
  | .tagged t => PublicTag r t

abbrev PublicExpr (r : Res) (e : Expr) : Prop :=
  e.Literals (fun v => Res.ValueRel r v v) (PublicPointer r)

abbrev PublicExprs (r : Res) (es : List Expr) : Prop :=
  Expr.listLiterals (fun v => Res.ValueRel r v v) (PublicPointer r) es

theorem pointer_rel_iff {r : Res} {l : Location} {tag : Tag} :
    Res.ScalarRel r (.ptr l tag) (.ptr l tag) ↔ PublicPointer r tag := by
  cases tag <;> simp [Res.ScalarRel, PublicPointer]

theorem public_result {r : Res} {v : Result} : PublicExpr r v.toExpr ↔ Res.ResultRel r v v := by
  cases v with
  | value v => rfl
  | place l t ty => simp [Result.toExpr, Expr.Literals, Res.ResultRel, value_refl_iff, pointer_rel_iff]

mutual

theorem literals_mono {v v' : Value → Prop} {p p' : Tag → Prop}
    (hv : ∀ x, v x → v' x) (hp : ∀ x, p x → p' x) (e : Expr)
    (ok : e.Literals v p) : e.Literals v' p' := by
  cases e <;> simp only [Expr.Literals] at ok ⊢
  all_goals first
    | exact hv _ ok
    | exact hp _ ok
    | exact literals_mono hv hp _ ok
    | exact ⟨literals_mono hv hp _ ok.1, literals_mono hv hp _ ok.2⟩
    | exact ⟨literals_mono hv hp _ ok.1, list_literals_mono hv hp _ ok.2⟩
termination_by structural e

theorem list_literals_mono {v v' : Value → Prop} {p p' : Tag → Prop}
    (hv : ∀ x, v x → v' x) (hp : ∀ x, p x → p' x) (es : List Expr)
    (ok : Expr.listLiterals v p es) : Expr.listLiterals v' p' es := by
  cases es with
  | nil => trivial
  | cons e es => exact ⟨literals_mono hv hp e ok.1, list_literals_mono hv hp es ok.2⟩
termination_by structural es

end

theorem public_code {r : Res} {e : Expr} (wellFormed : e.CodeWf) : PublicExpr r e :=
  literals_mono
    (fun _ noPtr => value_refl_iff.mpr fun s mem => by
      cases s with
      | ptr l t => exact False.elim (noPtr l t mem)
      | _ => trivial)
    (fun _ noPlace => False.elim noPlace) e wellFormed

theorem expr_mono {r frame : Res} {e : Expr}
    (v : ✓ (r • frame)) (ok : PublicExpr r e) : PublicExpr (r • frame) e :=
  literals_mono (fun _ => value_mono v)
    (fun t h => match t with
      | .untagged => trivial
      | .tagged _ => public_op_left v h) e ok

mutual

theorem subst_public {r : Res} (name : String) (v : Result) (okV : PublicExpr r v.toExpr)
    (e : Expr) (ok : PublicExpr r e) : PublicExpr r (e.subst name v) := by
  cases e <;> simp only [Expr.subst, Expr.Literals] at ok ⊢
  all_goals first
    | exact ok
    | split <;> first | exact okV | trivial
    | exact subst_public name v okV _ ok
    | exact ⟨subst_public name v okV _ ok.1, subst_public name v okV _ ok.2⟩
    | exact ⟨subst_public name v okV _ ok.1, subst_list_public name v okV _ ok.2⟩
    | refine ⟨subst_public name v okV _ ok.1, ?_⟩
      split
      · exact subst_public name v okV _ ok.2
      · split
        · exact ok.2
        · exact subst_public name v okV _ ok.2
termination_by structural e

theorem subst_list_public {r : Res} (name : String) (v : Result) (okV : PublicExpr r v.toExpr)
    (es : List Expr) (ok : PublicExprs r es) : PublicExprs r (Expr.substList name v es) := by
  cases es with
  | nil => trivial
  | cons e es => exact ⟨subst_public name v okV e ok.1, subst_list_public name v okV es ok.2⟩
termination_by structural es

end

theorem binder_public {r : Res} {b : Binder} {v : Result} {e : Expr}
    (okV : PublicExpr r v.toExpr) (ok : PublicExpr r e) : PublicExpr r (b.subst v e) := by
  cases b with
  | anon => exact ok
  | named name => exact subst_public name v okV e ok

theorem subst_args_public {r : Res} {binders : List Binder} {values : List Value} {e e' : Expr}
    (related : List.Forall₂ (Res.ValueRel r) values values)
    (ok : PublicExpr r e) (subst : Expr.substArgs binders values e = some e') :
    PublicExpr r e' := by
  induction binders generalizing values e with
  | nil =>
    cases values with
    | nil => cases subst; exact ok
    | cons => contradiction
  | cons binder binders ih =>
    cases values with
    | nil => contradiction
    | cons v vs =>
      cases related with
      | cons head rest =>
        exact ih rest (binder_public (v := .value v) (b := binder) head ok) subst

theorem args_eq {r : Res} {vs vt : List Value}
    (rel : List.Forall₂ (Res.ValueRel r) vs vt) : vs = vt := by
  induction rel with
  | nil => rfl
  | cons head _ ih => rw [value_eq head, ih]

theorem list_public_iff {r : Res} {es : List Expr} :
    PublicExprs r es ↔ ∀ e ∈ es, PublicExpr r e := by
  induction es with
  | nil => simp [Expr.listLiterals]
  | cons e es ih => simp only [Expr.listLiterals, ih, List.mem_cons, forall_eq_or_imp]

private theorem item_public {r r' : Res} {k : ContextItem} {e e' : Expr}
    (lift : ∀ e, PublicExpr r e → PublicExpr r' e)
    (ok : PublicExpr r (k.plug e)) :
    PublicExpr r e ∧ (PublicExpr r' e' → PublicExpr r' (k.plug e')) := by
  cases k <;> simp only [ContextItem.plug, Expr.Literals] at ok ⊢
  all_goals first
    | exact ⟨ok, id⟩
    | exact ⟨ok.1, fun h => ⟨h, lift _ ok.2⟩⟩
    | exact ⟨ok.2, fun h => ⟨lift _ ok.1, h⟩⟩
    | exact ⟨ok.1, fun h => ⟨h, list_public_iff.mpr fun x m =>
        lift x (list_public_iff.mp ok.2 x m)⟩⟩
    | have args := list_public_iff.mp ok.2
      refine ⟨args _ (by simp), fun h => ⟨lift _ ok.1, list_public_iff.mpr ?_⟩⟩
      intro x mem
      simp only [List.mem_append, List.mem_cons] at mem
      rcases mem with pre | rfl | post
      · exact lift _ (args _ (by simp [pre]))
      · exact h
      · exact lift _ (args _ (by simp [post]))

theorem context_public {r r' : Res} {k : Context} {e e' : Expr}
    (lift : ∀ e, PublicExpr r e → PublicExpr r' e)
    (ok : PublicExpr r (k.plug e)) :
    PublicExpr r e ∧ (PublicExpr r' e' → PublicExpr r' (k.plug e')) := by
  induction k generalizing e e' with
  | nil => exact ⟨ok, id⟩
  | cons item rest ih =>
    obtain ⟨hole, replug⟩ := ih (e := item.plug e) (e' := item.plug e') ok
    obtain ⟨head, fill⟩ := item_public lift hole
    exact ⟨head, fun h => replug (fill h)⟩

end Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.Reflexivity
