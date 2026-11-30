module

public import Silmaril.Compiler.C.Flow.Defs
public import Silmaril.Compiler.C.Sem.C0.Defs

/-! A scalar C17 fragment for x86-64 SysV LP64. The typed trees describe
initialized by-value formals and terminal pure control flow. -/

@[expose] public section

namespace Silmaril.Compiler.C.PureSpec

open Silmaril.Compile.C.Sem

inductive Scalar where
  | i32 | u32 | i64
  deriving DecidableEq, Repr

def Scalar.bytes : Scalar → Nat
  | .i32 | .u32 => 4
  | .i64 => 8

def Scalar.signed : Scalar → Bool
  | .u32 => false
  | _ => true

def Scalar.inRange (ty : Scalar) (value : Int) : Bool :=
  C0.inRange ty.bytes ty.signed value

def Scalar.wrap (ty : Scalar) (value : Int) : Int :=
  C0.wrap ty.bytes ty.signed value

structure Signature where
  params : List Scalar
  result : Scalar
  deriving DecidableEq, Repr

/-- Exact arity and representability as mathematical integers. -/
def inputDomain : List Scalar → List Int → Prop
  | [], [] => True
  | ty :: types, value :: values => ty.inRange value = true ∧ inputDomain types values
  | _, _ => False

inductive Comparison where
  | eq | lt | le | ge

def Comparison.test : Comparison → Int → Int → Bool
  | .eq => fun a b => decide (a = b)
  | .lt => fun a b => decide (a < b)
  | .le => fun a b => decide (a ≤ b)
  | .ge => fun a b => decide (a ≥ b)

/-- Operands are annotated after Clang's integer promotions and usual arithmetic
conversions. `signed32` uses this target's implementation-defined conversion
from unsigned int to int, by reducing modulo 2^32 and interpreting the sign bit. -/
inductive Expr (scope : List Scalar) : Scalar → Type where
  | literal (ty : Scalar) (value : Int) (fits : ty.inRange value = true) : Expr scope ty
  | arg {ty : Scalar} (slot : Nat) (found : scope[slot]? = some ty) : Expr scope ty
  | widen (value : Expr scope .i32) : Expr scope .i64
  | signed32 (value : Expr scope .u32) : Expr scope .i32
  | neg32 (value : Expr scope .i32) : Expr scope .i32
  | shl64 (value : Expr scope .i64) (count : Expr scope .i32) : Expr scope .i64
  | or64 (lhs rhs : Expr scope .i64) : Expr scope .i64
  | compare {ty : Scalar} (op : Comparison) (lhs rhs : Expr scope ty) : Expr scope .i32
  | and (lhs rhs : Expr scope .i32) : Expr scope .i32

def Expr.eval {scope : List Scalar} (args : List Int) :
    {ty : Scalar} → Expr scope ty → Except C0.Stop Int
  | _, .literal _ value _ => .ok value
  | ty, .arg slot _ => do
    let some value := args[slot]? | throw (.unsupported "missing formal")
    if ty.inRange value then return value
    else throw (.unsupported "formal outside its declared type")
  | _, .widen value => value.eval args
  | _, .signed32 value => (value.eval args).map (Scalar.i32.wrap)
  | _, .neg32 value => do
    let n ← value.eval args
    if Scalar.i32.inRange (-n) then return -n else C0.ub "signed negation overflow"
  | _, .shl64 value count => do C0.arith .shl 8 true (← value.eval args) (← count.eval args)
  | _, .or64 lhs rhs => do C0.arith .bor 8 true (← lhs.eval args) (← rhs.eval args)
  | _, .compare op lhs rhs => do return if op.test (← lhs.eval args) (← rhs.eval args) then 1 else 0
  | _, .and lhs rhs => do
    if (← lhs.eval args) = 0 then return 0
    else return if (← rhs.eval args) = 0 then 0 else 1

/-- Lower early-return sequences to terminal branches during extraction. The
return and every branch condition retain their types in Lean. -/
inductive Body (scope : List Scalar) (result : Scalar) where
  | ret (value : Expr scope result)
  | branch (test : Expr scope .i32) (yes no : Body scope result)

def Body.run {scope : List Scalar} {result : Scalar} (args : List Int) :
    Body scope result → Except C0.Stop Int
  | .ret value => value.eval args
  | .branch test yes no => do
    if (← test.eval args) = 0 then no.run args else yes.run args

/-- Same trees viewed by the Compact C flow interpreter. Tests and returns
carry only scalar values. The private state contains the initialized formals. -/
def Body.toFlow {scope : List Scalar} {result : Scalar} :
    Body scope result → Flow.Stmt Empty ((Expr scope .i32) ⊕ (Expr scope result))
  | .ret value => .ret (.inr value)
  | .branch test yes no => .branch (.inl test) yes.toFlow no.toFlow

def flowSemantics (scope : List Scalar) (result : Scalar) :
    Flow.Semantics Empty ((Expr scope .i32) ⊕ (Expr scope result)) (List Int) Int C0.Stop where
  eval expr args := ((expr.elim (Expr.eval args) (Expr.eval args))).map (·, args)
  initLocal decl := nomatch decl
  truth value := Flow.Step.pure (value != 0)

/-- Coordinates identify a declaration in the original byte stream. SHA-256
and the extraction profile are host provenance, checked by the replay tool. -/
structure Source where
  path : String
  sha256 : String
  start : Nat
  stop : Nat
  preprocessedSha256 : String
  deriving DecidableEq, Repr

structure Contract where
  symbol : String
  source : Source
  signature : Signature
  result : List Int → Int

def Contract.domain (spec : Contract) (args : List Int) : Prop :=
  inputDomain spec.signature.params args

/-- Source-level observation. The activation has no access to the caller's
frame, and the fragment has no source-level effects or imports. -/
def Contract.denotes {Frame : Type} (spec : Contract) (args : List Int)
    (before : Frame) (value : Int) (after : Frame) : Prop :=
  spec.domain args ∧ value = spec.result args ∧ after = before

def Body.denotes {scope : List Scalar} {result : Scalar} {Frame : Type}
    (body : Body scope result) (args : List Int) (before : Frame) (value : Int)
    (after : Frame) : Prop :=
  inputDomain scope args ∧ body.run args = .ok value ∧ after = before

/-- Publication requires defined execution over the entire declared domain
and checks agreement with the actual exposed result function. -/
structure Contract.Checked (spec : Contract)
    (body : Body spec.signature.params spec.signature.result) : Prop where
  evaluates : ∀ args, spec.domain args → body.run args = .ok (spec.result args)
  outputInRange : ∀ args, spec.domain args → spec.signature.result.inRange (spec.result args) = true

end Silmaril.Compiler.C.PureSpec
