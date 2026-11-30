module

public import Silmaril.Compiler.C.Flow.Defs
public import Silmaril.Compiler.C.Sem.C0.Defs

/-! A scalar C17 fragment for x86-64 SysV LP64. The typed trees describe
initialized by-value formals, immutable scalar bindings and pure control flow. -/

@[expose] public section

namespace Silmaril.Compiler.C.PureSpec

open Silmaril.Compile.C.Sem

inductive Scalar where
  | i32 | u32 | i64 | u16 | u64
  deriving DecidableEq, Repr

def Scalar.bytes : Scalar → Nat
  | .i32 | .u32 => 4
  | .i64 | .u64 => 8
  | .u16 => 2

def Scalar.signed : Scalar → Bool
  | .u32 | .u16 | .u64 => false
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
inductive Expr : List Scalar → Scalar → Type where
  | literal {scope : List Scalar} (ty : Scalar) (value : Int)
      (fits : ty.inRange value = true) : Expr scope ty
  /-- Read a formal or a local from the current scope. -/
  | arg {scope : List Scalar} {ty : Scalar} (slot : Nat)
      (found : scope[slot]? = some ty) : Expr scope ty
  | widen {scope : List Scalar} (value : Expr scope .i32) : Expr scope .i64
  | signed32 {scope : List Scalar} (value : Expr scope .u32) : Expr scope .i32
  | narrow16 {scope : List Scalar} (value : Expr scope .i32) : Expr scope .u16
  | neg32 {scope : List Scalar} (value : Expr scope .i32) : Expr scope .i32
  | sub32 {scope : List Scalar} (lhs rhs : Expr scope .i32) : Expr scope .i32
  | shl32 {scope : List Scalar} (value count : Expr scope .i32) : Expr scope .i32
  | shl64 {scope : List Scalar} (value : Expr scope .i64) (count : Expr scope .i32) : Expr scope .i64
  | or64 {scope : List Scalar} (lhs rhs : Expr scope .i64) : Expr scope .i64
  /-- GCC and Clang `__builtin_clzll` for a 64-bit unsigned long long. -/
  | clzll {scope : List Scalar} (value : Expr scope .u64) : Expr scope .i32
  | compare {scope : List Scalar} {ty : Scalar} (op : Comparison)
      (lhs rhs : Expr scope ty) : Expr scope .i32
  | and {scope : List Scalar} (lhs rhs : Expr scope .i32) : Expr scope .i32
  | select {scope : List Scalar} {ty : Scalar}
      (test : Expr scope .i32) (yes no : Expr scope ty) : Expr scope ty
  | bind {scope : List Scalar} {ty result : Scalar}
      (init : Expr scope ty) (next : Expr (ty :: scope) result) : Expr scope result

def Expr.eval : {scope : List Scalar} → (args : List Int) →
    {ty : Scalar} → Expr scope ty → Except C0.Stop Int
  | _, _, _, .literal _ value _ => .ok value
  | _, args, ty, .arg slot _ => do
    let some value := args[slot]? | throw (.unsupported "missing scalar binding")
    if ty.inRange value then return value
    else throw (.unsupported "scalar binding outside its declared type")
  | _, args, _, .widen value => value.eval args
  | _, args, _, .signed32 value => (value.eval args).map (Scalar.i32.wrap)
  | _, args, _, .narrow16 value => (value.eval args).map (Scalar.u16.wrap)
  | _, args, _, .neg32 value => do
    let n ← value.eval args
    if Scalar.i32.inRange (-n) then return -n else C0.ub "signed negation overflow"
  | _, args, _, .sub32 lhs rhs => do C0.arith .sub 4 true (← lhs.eval args) (← rhs.eval args)
  | _, args, _, .shl32 value count => do C0.arith .shl 4 true (← value.eval args) (← count.eval args)
  | _, args, _, .shl64 value count => do C0.arith .shl 8 true (← value.eval args) (← count.eval args)
  | _, args, _, .or64 lhs rhs => do C0.arith .bor 8 true (← lhs.eval args) (← rhs.eval args)
  | _, args, _, .clzll value => do
    let n ← value.eval args
    if n = 0 then C0.ub "__builtin_clzll on zero"
    else return Int.ofNat (63 - Nat.log2 n.toNat)
  | _, args, _, .compare op lhs rhs => do
    return if op.test (← lhs.eval args) (← rhs.eval args) then 1 else 0
  | _, args, _, .and lhs rhs => do
    if (← lhs.eval args) = 0 then return 0
    else return if (← rhs.eval args) = 0 then 0 else 1
  | _, args, _, .select test yes no => do
    if (← test.eval args) = 0 then no.eval args else yes.eval args
  | _, args, _, .bind init next => do next.eval ((← init.eval args) :: args)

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
  /-- An additional condition on inputs that already fit the signature. -/
  precondition : Option (List Int → Prop) := none

def definedInputDomain (types : List Scalar) (extra : Option (List Int → Prop))
    (args : List Int) : Prop :=
  match extra with
  | none => inputDomain types args
  | some admits => inputDomain types args ∧ admits args

def Contract.domain (spec : Contract) (args : List Int) : Prop :=
  definedInputDomain spec.signature.params spec.precondition args

/-- Source-level observation. The activation has no access to the caller's
frame, and the fragment has no source-level effects or imports. -/
def Contract.denotes {Frame : Type} (spec : Contract) (args : List Int)
    (before : Frame) (value : Int) (after : Frame) : Prop :=
  spec.domain args ∧ value = spec.result args ∧ after = before

def Body.denotes {scope : List Scalar} {result : Scalar} {Frame : Type}
    (body : Body scope result) (args : List Int) (before : Frame) (value : Int)
    (after : Frame) (precondition : Option (List Int → Prop) := none) : Prop :=
  definedInputDomain scope precondition args ∧ body.run args = .ok value ∧ after = before

/-- Publication requires defined execution over the entire declared domain
and checks agreement with the actual exposed result function. -/
structure Contract.Checked (spec : Contract)
    (body : Body spec.signature.params spec.signature.result) : Prop where
  evaluates : ∀ args, spec.domain args → body.run args = .ok (spec.result args)
  outputInRange : ∀ args, spec.domain args → spec.signature.result.inRange (spec.result args) = true

end Silmaril.Compiler.C.PureSpec
