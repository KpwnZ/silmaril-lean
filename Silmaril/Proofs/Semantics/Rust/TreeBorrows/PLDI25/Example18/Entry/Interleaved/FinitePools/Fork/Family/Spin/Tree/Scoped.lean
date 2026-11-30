module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
open OpenCall (seq)

private theorem set_same (env : Bindings) (name : String) (first second : Option Sparse.Scalar) :
    (env.set name first).set name second = env.set name second := by
  funext use
  by_cases same : use = name <;> simp [Bindings.set, same]

private theorem set_commute (env : Bindings) {x y : String} (apart : x ≠ y) (v w : Option Sparse.Scalar) :
    (env.set x v).set y w = (env.set y w).set x v := by
  funext use
  by_cases atX : use = x
  · subst use
    simp [Bindings.set, apart]
  · by_cases atY : use = y <;> simp [Bindings.set, atX, atY, Ne.symm apart]

private theorem operand_substitute (operand : Operand) (target : Bool) (env : Bindings)
    (name : String) (value : Sparse.Scalar) :
    (operand.code target (env.set name none)).subst name (.val [value]) =
      operand.code target (env.set name (some value)) := by
  cases operand with
  | literal => simp [Operand.code, Expr.subst]
  | bound use =>
    by_cases same : use = name
    · simp [Operand.code, Bindings.set, Expr.subst, same, Result.toExpr]
    · cases lookup : env use <;> simp [Operand.code, Bindings.set, Expr.subst, same, lookup]

theorem scoped_substitute (body : ScopedPrefix) (target : Bool) (env : Bindings)
    (name : String) (value : Sparse.Scalar) :
    (body.code target (env.set name none)).subst name (.val [value]) =
      body.code target (env.set name (some value)) := by
  induction body generalizing env with
  | done => simp [ScopedPrefix.code, Expr.subst]
  | read binder place body ih =>
    by_cases same : binder = name
    · subst binder
      simp [ScopedPrefix.code, Expr.subst, set_same]
    · simp only [ScopedPrefix.code, Expr.subst, Option.some.injEq, same, ite_false]
      rw [set_commute env (Ne.symm same) none none, ih, set_commute env same none (some value)]
  | store place operand rest ih =>
    simp only [ScopedPrefix.code, seq, Expr.subst, reduceCtorEq, ite_false]
    rw [operand_substitute, ih]

theorem bindings_extend {r : OpenCall.ScalarRel} {scope : List String} {t s : Bindings}
    {name : String} {v w : Sparse.Scalar} (related : Bindings.Related r scope t s) (values : r v w) :
    Bindings.Related r (name :: scope) (t.set name (some v)) (s.set name (some w)) := by
  intro use member
  by_cases same : use = name
  · subst use
    exact ⟨v, w, by simp [Bindings.set], by simp [Bindings.set], values⟩
  · obtain ⟨oldT, oldS, heapT, heapS, old⟩ := related use ((List.mem_cons.mp member).resolve_left same)
    exact ⟨oldT, oldS, by simp [Bindings.set, same, heapT], by simp [Bindings.set, same, heapS], old⟩

theorem operand_values {r : OpenCall.ScalarRel} {scope : List String} {t s : Bindings} {operand : Operand}
    (cert : operand.Certified r scope) (related : Bindings.Related r scope t s) :
    ∃ v w, operand.code true t = .val [v] ∧ operand.code false s = .val [w] ∧ r v w := by
  cases operand with
  | literal => exact ⟨_, _, rfl, rfl, cert⟩
  | bound use =>
    obtain ⟨v, w, heapT, heapS, values⟩ := related use cert
    exact ⟨v, w, by simp [Operand.code, heapT], by simp [Operand.code, heapS], values⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
