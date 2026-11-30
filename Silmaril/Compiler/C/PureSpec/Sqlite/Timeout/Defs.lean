module

public import Silmaril.Compiler.C.PureSpec.Defs

/-! A source adapter for the SQLite timeout prototype. Opaque pointer values
can occur in initialized formals and can be discarded. Arithmetic uses only
the projected integer formals. -/

@[expose] public section

namespace Silmaril.Compiler.C.PureSpec.Sqlite.Timeout

open Silmaril.Compile.C.Sem

inductive ParamType where
  | sqlite3Ptr | i32
  deriving DecidableEq

def ParamType.Value (Pointer : Type) : ParamType → Type
  | .sqlite3Ptr => Pointer
  | .i32 => BitVec 32

def scalarScope : List ParamType → List Scalar
  | [] => []
  | .sqlite3Ptr :: rest => scalarScope rest
  | .i32 :: rest => .i32 :: scalarScope rest

/-- The type of the opaque carrier represents admitted initialized C pointer
values. Every integer argument carries exactly the bits of an initialized int. -/
inductive Arguments (Pointer : Type) : List ParamType → Type where
  | nil : Arguments Pointer []
  | cons {ty : ParamType} {scope : List ParamType}
      (value : ty.Value Pointer) (rest : Arguments Pointer scope) : Arguments Pointer (ty :: scope)

def Arguments.integers {Pointer : Type} : {scope : List ParamType} → Arguments Pointer scope → List Int
  | [], .nil => []
  | .sqlite3Ptr :: _, .cons _ rest => rest.integers
  | .i32 :: _, .cons value rest => (BitVec.toInt value) :: rest.integers

/-- A discard reads an existing, initialized, unqualified formal by value. -/
def Arguments.read {Pointer : Type} : {scope : List ParamType} →
    Arguments Pointer scope → {ty : ParamType} → (slot : Nat) → scope[slot]? = some ty →
      ty.Value Pointer
  | [], .nil, _, _, found => by simp at found
  | _ :: _, .cons value _, _, 0, found => (Option.some.inj found) ▸ value
  | _ :: _, .cons _ rest, _, slot + 1, found => rest.read slot found

inductive Body (scope : List ParamType) where
  | ret (value : Expr (scalarScope scope) .i32)
  | branch (test : Expr (scalarScope scope) .i32) (yes no : Body scope)
  | discard {ty : ParamType} (slot : Nat) (found : scope[slot]? = some ty) (next : Body scope)

/-- Eliminate discarded reads before running the scalar interpreter. The
slot witness makes every discarded read total on initialized arguments. -/
def Body.toScalar {Pointer : Type} {scope : List ParamType} (args : Arguments Pointer scope) :
    Body scope → PureSpec.Body (scalarScope scope) .i32
  | .ret value => .ret value
  | .branch test yes no => .branch test (yes.toScalar args) (no.toScalar args)
  | .discard slot found next =>
    let _ := args.read slot found
    next.toScalar args

def Body.run {Pointer : Type} {scope : List ParamType} (args : Arguments Pointer scope)
    (body : Body scope) : Except C0.Stop Int :=
  (body.toScalar args).run args.integers

structure Formal where
  name : String
  type : ParamType

structure Contract where
  symbol : String
  source : Source
  formals : List Formal
  result : {Pointer : Type} → Arguments Pointer (formals.map (·.type)) → Int

def Contract.denotes {Pointer Frame : Type} (spec : Contract)
    (args : Arguments Pointer (spec.formals.map (·.type))) (before : Frame)
    (value : Int) (after : Frame) : Prop :=
  value = spec.result args ∧ after = before

def Body.denotes {Pointer Frame : Type} {scope : List ParamType} (body : Body scope)
    (args : Arguments Pointer scope) (before : Frame) (value : Int) (after : Frame) : Prop :=
  body.run args = .ok value ∧ after = before

/-- Successful executions and a representable C int result for the entire
typed input domain. The pointer carrier stays abstract. -/
structure Contract.Checked (spec : Contract) (body : Body (spec.formals.map (·.type))) : Prop where
  evaluates : ∀ {Pointer : Type} (args : Arguments Pointer (spec.formals.map (·.type))),
    body.run args = .ok (spec.result args)
  outputInRange : ∀ {Pointer : Type} (args : Arguments Pointer (spec.formals.map (·.type))),
    Scalar.i32.inRange (spec.result args) = true

end Silmaril.Compiler.C.PureSpec.Sqlite.Timeout
