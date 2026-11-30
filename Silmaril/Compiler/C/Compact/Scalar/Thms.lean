module

public import Silmaril.Compiler.C.Compact.Scalar.Defs
import Silmaril.Compiler.C.Flow.Thms
import Silmaril.Proofs.Compiler.C.CompactScalar.Flow
import Silmaril.Proofs.Compiler.C.CompactScalar.Integer

public section
namespace Silmaril.Compiler.C.Compact.Scalar

open Silmaril.Compile.C Silmaril.Compile.C.Sem Silmaril.Cerberus

theorem cast_eq_c0 (ty : IntType) (value : Int) (accepted : ty.castDefined value = true) :
    ty.cast value = C0.convTo (ofIntegerType ty.cInteger) value :=
  Proofs.Compiler.C.CompactScalar.cast_eq_c0 ty value accepted

theorem cast_inRange {ty : IntType} {value : Int} (valid : ty.inRange value = true) :
    ty.cast value = .ok value :=
  Proofs.Compiler.C.CompactScalar.cast_inRange valid

theorem cast_unsigned {ty : IntType} (unsigned : ty.signed = false) (value : Int) :
    ty.cast value = .ok (value % (2 ^ (8 * ty.bytes) : Int)) :=
  Proofs.Compiler.C.CompactScalar.cast_unsigned unsigned value

theorem cast_signed_rejected {ty : IntType} (signed : ty.signed = true) {value : Int}
    (outside : ty.inRange value = false) :
    ty.cast value = .error (.unsupported "compact scalar signed cast outside destination range") :=
  Proofs.Compiler.C.CompactScalar.cast_signed_rejected signed outside

theorem defined_cast (read : Nat → Option Int) (destination : IntType) (operand : Expr) :
    (Expr.cast destination operand).defined read ↔
      ∃ value, operand.eval read = .ok value ∧ destination.castDefined value = true :=
  Proofs.Compiler.C.CompactScalar.defined_cast read destination operand

theorem eval_inRange (read : Nat → Option Int) (expr : Expr) {value : Int}
    (evaluated : expr.eval read = .ok value) : expr.type.inRange value = true :=
  Proofs.Compiler.C.CompactScalar.eval_inRange read expr evaluated

theorem TypedExpr.eval_inRange {ty : IntType} (read : Nat → Option Int) (expr : TypedExpr ty)
    {value : Int} (evaluated : expr.eval read = .ok value) : ty.inRange value = true := by
  simpa only [expr.property] using Scalar.eval_inRange read expr.val evaluated

theorem asSignedInt_of_type {expr : Expr} (isInt : expr.type = .int) :
    expr.asSignedInt = some ⟨expr, isInt⟩ := by
  simp [Expr.asSignedInt, isInt]

theorem asSignedInt_value {expr : Expr} {typed : TypedExpr .int}
    (projected : expr.asSignedInt = some typed) : typed.val = expr :=
  Proofs.Compiler.C.CompactScalar.asSignedInt_value projected

theorem admit_sound {scope : List IntType} {expected : IntType} {expr : Expr}
    {typed : TypedExpr expected} (admitted : expr.admit scope expected = .ok typed) :
    typed.val = expr ∧ expr.scoped scope = true :=
  Proofs.Compiler.C.CompactScalar.admit_sound admitted

theorem eval_result {expr : Expr} {entry updated : State} {value : Value}
    (evaluated : semantics.eval expr entry = .ok (value, updated)) :
    expr.eval entry.read = .ok value.integer ∧ value.type = expr.type ∧ updated = entry :=
  Proofs.Compiler.C.CompactScalar.eval_result evaluated

theorem semantics_agrees : Flow.Semantics.Agrees semantics semantics Eq Expr.Rel Eq Eq Eq :=
  Proofs.Compiler.C.CompactScalar.semantics_agrees

/-- Same-type cast replacement lifts through matched declarations and
statements, preserving the typed return, state, fallthrough and exact stop. -/
theorem body_run_agrees {lhs rhs : Flow.Body Decl Expr}
    (decls : Flow.Decls.Rel Eq Expr.Rel lhs.decls rhs.decls)
    (code : Flow.Stmt.Rel Eq Expr.Rel lhs.code rhs.code) :
    Flow.Step.Agrees Eq Eq (Flow.Control.Rel Eq) (lhs.run semantics) (rhs.run semantics) :=
  Flow.Body.run_agrees decls code semantics_agrees

/-- Successful scalar evaluation agrees with C0 on the canonical Ail
expression. The corresponding reads, including object identities in the
activation, are supplied by the caller. -/
theorem eval_toAil (read : Nat → Option Int) (symbol : Nat → Sym)
    (program : C0.Prog) (fn : C0.FunDef) (env : C0.Env)
    (readAgrees : ∀ index value, read index = some value → C0.readVar fn env (symbol index) = .ok value)
    (expr : Expr) (fuel : Nat) (enough : expr.depth ≤ fuel) {value : Int}
    (evaluated : expr.eval read = .ok value) :
    C0.evalE program fuel fn (expr.toAil symbol) env = .ok (value, env) :=
  Proofs.Compiler.C.CompactScalar.eval_toAil read symbol program fn env readAgrees
    expr fuel enough evaluated

end Silmaril.Compiler.C.Compact.Scalar
