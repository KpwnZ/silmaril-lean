module

public import Silmaril.Compiler.C.Sem.C0.Defs

/-! LP64 integer constants, initialized slots and explicit casts. Signed casts
outside the destination range are outside this fragment. -/

@[expose] public section
namespace Silmaril.Compiler.C.Compact.Scalars

open Silmaril.Cerberus Silmaril.Cerberus.Ail
open Silmaril.Compile.C Silmaril.Compile.C.Sem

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

end Silmaril.Compiler.C.Compact.Scalars
