module

public import Silmaril.Compiler.C.Sem.C0.Defs
public import Silmaril.Compiler.C.Flow.Defs

/-! LP64 integer constants, initialized slots and explicit casts. Signed casts
outside the destination range are outside this fragment. -/

@[expose] public section
namespace Silmaril.Compiler.C.Compact.Scalar

open Silmaril.Cerberus Silmaril.Cerberus.Ail
open Silmaril.Compile.C Silmaril.Compile.C.Sem

abbrev Stop := C0.Stop

def slotLimit : Nat := 256
def expressionLimit : Nat := 256

inductive IntType where
  | schar | uchar | int | uint | long | ulong
  deriving DecidableEq, Repr

def IntType.cInteger : IntType → IntegerType
  | .schar => .signed .ichar
  | .uchar => .unsigned .ichar
  | .int => .signed .int
  | .uint => .unsigned .int
  | .long => .signed .long
  | .ulong => .unsigned .long

def IntType.bytes (ty : IntType) : Nat := (intLayout ty.cInteger).1
def IntType.signed (ty : IntType) : Bool := (intLayout ty.cInteger).2
def IntType.inRange (ty : IntType) : Int → Bool := C0.inRange ty.bytes ty.signed
def IntType.ctype (ty : IntType) : Ctype := .mk [] (.basic (.integer ty.cInteger))

/-- The input is already a mathematical value of the operand's type. -/
def IntType.castDefined (destination : IntType) (value : Int) : Bool :=
  !destination.signed || destination.inRange value

def IntType.cast (destination : IntType) (value : Int) : Except C0.Stop Int :=
  if destination.castDefined value then C0.convTo (ofIntegerType destination.cInteger) value
  else .error (.unsupported "compact scalar signed cast outside destination range")

/-- Canonical decimal tokens use no suffix, U, L or UL. Narrow values are
introduced by casts or read from initialized slots. -/
def IntType.literalFits (ty : IntType) (value : Int) : Bool :=
  match ty with
  | .schar | .uchar => false
  | _ => 0 ≤ value && ty.inRange value

def IntType.suffix : IntType → Option IntegerSuffix
  | .uint => some .u
  | .long => some .l
  | .ulong => some .ul
  | _ => none

inductive Expr where
  | literal (ty : IntType) (value : Int)
  | slot (ty : IntType) (index : Nat)
  | cast (destination : IntType) (operand : Expr)
  deriving DecidableEq, Repr

def Expr.type : Expr → IntType
  | .literal ty _ | .slot ty _ | .cast ty _ => ty

/-- The integer result family over the same tree used by the fixture reader. -/
abbrev TypedExpr (ty : IntType) := {expr : Expr // expr.type = ty}

def Expr.typed (expr : Expr) : TypedExpr expr.type := ⟨expr, rfl⟩

def TypedExpr.cast (destination : IntType) {source : IntType} (operand : TypedExpr source) :
    TypedExpr destination :=
  ⟨.cast destination operand.val, rfl⟩

/-- Check the result type for a signed-`int` consumer. Conversions are explicit
cast nodes. Scope and dynamic definedness are checked separately. -/
def Expr.asSignedInt (expr : Expr) : Option (TypedExpr .int) :=
  if h : expr.type = .int then some ⟨expr, h⟩ else none

def Expr.depth : Expr → Nat
  | .literal .. | .slot .. => 1
  | .cast _ operand => operand.depth + 1

def Expr.scoped (scope : List IntType) : Expr → Bool
  | .literal ty value => ty.literalFits value
  | .slot ty index => scope[index]? == some ty
  | .cast _ operand => operand.scoped scope

def Expr.checkScope (scope : List IntType) (expr : Expr) : Except Stop Unit :=
  if scope.length ≤ slotLimit && expr.depth ≤ expressionLimit then
    if expr.scoped scope then .ok ()
    else .error (.unsupported "compact scalar literal or slot outside typed scope")
  else .error (.unsupported "compact scalar scope or expression limit")

/-- Static admission for a template fill, including the declared result type. -/
def Expr.admit (scope : List IntType) (expected : IntType) (expr : Expr) :
    Except Stop (TypedExpr expected) := do
  expr.checkScope scope
  if typed : expr.type = expected then return ⟨expr, typed⟩
  else throw (.unsupported "compact scalar result type mismatch")

/-- A successful slot read supplies a value in its annotated type. A missing
or ill-typed input and a rejected cast are fragment stops. -/
def Expr.eval (read : Nat → Option Int) : Expr → Except C0.Stop Int
  | .literal ty value =>
      if ty.literalFits value then .ok value
      else .error (.unsupported "invalid compact scalar literal")
  | .slot ty index => do
      let some value := read index | throw (.unsupported "missing compact scalar slot")
      if ty.inRange value then return value
      else throw (.unsupported "compact scalar slot outside its type range")
  | .cast destination operand => do destination.cast (← operand.eval read)

def TypedExpr.eval {ty : IntType} (read : Nat → Option Int) (expr : TypedExpr ty) :
    Except C0.Stop Int :=
  expr.val.eval read

/-- Candidate dynamic side condition for templates. Check scope separately. -/
def Expr.defined (read : Nat → Option Int) (expr : Expr) : Prop :=
  ∃ value, expr.eval read = .ok value

def IntType.ailCategory (ty : IntType) : GenTypeCategory :=
  .rvalue (.basic (.integer (.concrete ty.cInteger)))

/-- Construct the canonical Ail expression for a scoped tree. The caller
supplies the slot symbols and must relate their C0 values to slot reads. -/
def Expr.toAil (symbol : Nat → Sym) : Expr → TypedExpression
  | .literal ty value => .mk ty.ailCategory [] .unknown
      (.const (.integer (.iconstant value .decimal ty.suffix)))
  | .slot ty index => .mk ty.ailCategory [] .unknown
      (.rvalue (.mk (.lvalue ⟨false, false, false⟩ ty.ctype false) [] .unknown (.ident (symbol index))))
  | .cast ty operand => .mk ty.ailCategory [] .unknown
      (.cast ⟨false, false, false⟩ ty.ctype (operand.toAil symbol))

abbrev Decl := IntType

structure Value where
  type : IntType
  integer : Int
  deriving DecidableEq, Repr

/-- Initialized slots of a normalized activation, in declaration order. -/
abbrev State := Array Value

def State.scope (state : State) : List IntType := state.toList.map (·.type)
def State.read (state : State) (index : Nat) : Option Int := state[index]?.map (·.integer)

/-- Appending a declaration requires a representable value of the declared
type. Put the cast in the initializer when a conversion is needed. -/
def semantics : Flow.Semantics Decl Expr State Value Stop where
  eval expr state := do
    expr.checkScope state.scope
    let value ← expr.eval state.read
    return (⟨expr.type, value⟩, state)
  initLocal decl value state := do
    unless state.size < slotLimit do throw (.unsupported "compact scalar slot limit")
    unless value.type = decl && decl.inRange value.integer do
      throw (.unsupported "compact scalar declaration type or value mismatch")
    return ((), state.push value)
  truth value state :=
    if value.type.inRange value.integer then .ok (value.integer != 0, state)
    else .error (.unsupported "compact scalar condition outside its type range")

/-- Observe fallthrough, stop, or a representable signed-`int` result. -/
def observeSignedInt : Except Stop (Flow.Control Value × State) → Except Stop (Option Int)
  | .ok (.next, _) => .ok none
  | .ok (.returned value, _) =>
    if value.type = .int && IntType.int.inRange value.integer then .ok (some value.integer)
    else .error (.unsupported "compact scalar return is not a signed int")
  | .error stop => .error stop

/-- A local expression replacement that preserves type, scope and evaluation.
The bound leaves room for the inserted cast. -/
inductive Expr.Rel : Expr → Expr → Prop where
  | same (expr : Expr) : Rel expr expr
  | castSelf {expr : Expr} (room : expr.depth < expressionLimit) :
      Rel (.cast expr.type expr) expr

end Silmaril.Compiler.C.Compact.Scalar
