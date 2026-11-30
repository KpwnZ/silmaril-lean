module

public import Silmaril.X86.PureLeaf.Contract.Defs

/-! # Canonical i32 result expressions for straight-line SysV leaves

The machine-facing IR remains `RegisterOp`. This projection substitutes the
values of scratch registers and turns a live CMP/CMOVGE into a signed select.
-/

@[expose] public section

namespace Silmaril.X86.PureLeaf.Canonical

/-- Positions of low-32-bit integer inputs at a SysV AMD64 entry. -/
inductive Arg where
  | first | second | third | fourth | fifth | sixth
  deriving DecidableEq, Repr

def Arg.reg : Arg → Reg
  | .first => .rdi
  | .second => .rsi
  | .third => .rdx
  | .fourth => .rcx
  | .fifth => .r8
  | .sixth => .r9

abbrev Inputs := Arg → BitVec 32

def inputs (s : State) : Inputs := fun arg => (s.read arg.reg).setWidth 32

/-- An i32 return expression. Constants, masks, additions and comparisons are
all width 32. Each argument is named by its ABI position. -/
inductive Expr where
  | arg (position : Arg)
  | literal (value : BitVec 32)
  | addImm (value : Expr) (offset : BitVec 32)
  | andImm (value : Expr) (mask : BitVec 32)
  | ifSlt (left : Expr) (right : BitVec 32) (yes no : Expr)
  deriving DecidableEq, Repr

def Expr.eval (xs : Inputs) : Expr → BitVec 32
  | .arg position => xs position
  | .literal value => value
  | .addImm value offset => value.eval xs + offset
  | .andImm value mask => value.eval xs &&& mask
  | .ifSlt left right yes no => if (left.eval xs).slt right then yes.eval xs else no.eval xs

/-- Kinds of mismatch at the byte gate, in an offered body, or during
projection to the declared inputs. -/
inductive Rejection where
  | abi | extent | relocations | unsupportedCalls | decode | returnShape
  | unsupportedInstruction (instruction : Ext.Instr)
  | bodyMismatch
  | unsupportedOp (op : RegisterOp)
  | unknownRegister (reg : Reg)
  | comparisonUnavailable
  deriving DecidableEq, Repr

/-- Known low words and the operands of the live CMP, if one is known.
Unknown entry scratch registers and flags cannot contribute to the result. -/
structure SymbolicState where
  regs : Reg → Option Expr
  cmp : Option (Expr × BitVec 32)

def SymbolicState.initial (args : List Arg) : SymbolicState :=
  ⟨fun reg => (args.find? fun arg => decide (arg.reg = reg)).map Expr.arg, none⟩

def SymbolicState.write (s : SymbolicState) (reg : Reg) (e : Expr) : SymbolicState :=
  { s with regs := fun r => if r = reg then some e else s.regs r }

def SymbolicState.read (s : SymbolicState) (reg : Reg) : Except Rejection Expr :=
  match s.regs reg with
  | some value => .ok value
  | none => .error (.unknownRegister reg)

/-- Translate LEA's zero displacement to the original argument. -/
def add (value : Expr) (offset : BitVec 32) : Expr :=
  if offset = 0 then value else .addImm value offset

def normalizeStep (s : SymbolicState) : RegisterOp → Except Rejection SymbolicState
  | .move32 dst value => .ok (s.write dst.reg (.literal value))
  | .copy32 dst src => do return s.write dst.reg (← s.read src)
  | .zero32 dst => .ok { s.write dst.reg (.literal 0) with cmp := none }
  | .leaArg offset => do return s.write .rax (add (← s.read .rdi) offset)
  | .andMask mask => do
    let value ← s.read .rax
    return { s.write .rax (.andImm value (mask.signExtend 32)) with cmp := none }
  | .cmpImm8 src imm => do return { s with cmp := some (← s.read src, imm.signExtend 32) }
  | .selectGe32 dst src => do
    let some (left, right) := s.cmp | throw .comparisonUnavailable
    return s.write dst.reg (.ifSlt left right (← s.read dst.reg) (← s.read src))
  | op => .error (.unsupportedOp op)

def normalizeFrom (s : SymbolicState) : List RegisterOp → Except Rejection Expr
  | [] => s.read .rax
  | op :: rest => normalizeStep s op >>= fun next => normalizeFrom next rest

def normalize (args : List Arg) (ops : List RegisterOp) : Except Rejection Expr :=
  normalizeFrom (.initial args) ops

def writeReg : Reg → Option WriteReg32
  | .rax => some .eax
  | .rcx => some .ecx
  | .rdx => some .edx
  | _ => none

def lowerInstruction : Ext.Instr → Option RegisterOp
  | .movI32 dst value => (writeReg dst).map (.move32 · value)
  | .mov .d (.reg dst) src => (writeReg dst).map (.copy32 · src)
  | .alu .d .xor (.reg dst) src | .aluR .d .xor dst (.reg src) =>
    if dst = src then (writeReg dst).map .zero32 else none
  | .lea .d .rax addr =>
    if addr.base = .reg .rdi ∧ addr.index = none then some (.leaArg addr.disp)
    else none
  | .aluI8 .d .and (.reg .rax) mask => some (.andMask mask)
  | .aluI8 .d .cmp (.reg src) imm => some (.cmpImm8 src imm)
  | .cmov .d .ge dst (.reg src) => (writeReg dst).map (.selectGe32 · src)
  | _ => none

def lowerCode : List Ext.Instr → Except Rejection (List RegisterOp)
  | [.ret] => .ok []
  | [] | .ret :: _ => .error .returnShape
  | instruction :: rest => do
    let some op := lowerInstruction instruction | throw (.unsupportedInstruction instruction)
    return op :: (← lowerCode rest)

/-- Validate the exact entry region. The optional body accepts proposals in the
existing register IR, including ones stored behind a DASL target reference.
The current profile has a closed call interface. -/
def validate (f : FunctionObject) (args : List Arg) (calls : List String := [])
    (body : Option (List RegisterOp) := none) : Except Rejection Expr :=
  if f.abi ≠ .sysv64 then .error .abi
  else if f.entryOffset ≠ 0 ∨ f.body.isEmpty ∨ f.region.base + f.body.length ≥ 2 ^ 47 then
    .error .extent
  else if !f.relocationOffsets.isEmpty then .error .relocations
  else if !calls.isEmpty then .error .unsupportedCalls
  else match f.decode with
    | none => .error .decode
    | some code =>
      (match body with
       | some ops => Except.ok ops
       | none => lowerCode code).bind fun ops =>
        if checkRegisterOps false code ops then normalize args ops else .error .bodyMismatch

/-- Semantic agreement on an input domain. Equality of expression syntax
implies equality of denotation on every domain. -/
def AgreesOn (domain : Inputs → Prop) (ir : Expr) (spec : Inputs → BitVec 32) : Prop :=
  ∀ xs, domain xs → ir.eval xs = spec xs

/-- Memory and FS base are unchanged. RIP and RSP implement the one return.
The body may use RAX, RCX, RDX and arithmetic flags. -/
structure Frame (initial : MState) (exit : Word) (final : MState) : Prop where
  memory : final.memory = initial.memory
  fsBase : final.core.fsBase = initial.core.fsBase
  rip : final.core.rip = exit
  rsp : final.core.read .rsp = initial.core.read .rsp + 8#64
  gpr : ∀ r, r ≠ .rsp → r ≠ .rax → r ≠ .rcx → r ≠ .rdx →
    final.core.read r = initial.core.read r

/-- Finite first return, including the exact data-access trace and the frame,
for every admitted state whose projected input is in the domain. -/
structure CorrectOn (f : FunctionObject) (domain : Inputs → Prop) (result : Inputs → BitVec 32) :
    Prop where
  run : ∀ {bias m exit}, EntryMapped f bias m → CallReady m exit → domain (inputs m.core) →
    ∃ steps final, FirstReturn exit (m.core.read .rsp).toNat steps m final ∧
      Frame m exit final ∧ (final.core.read .rax).setWidth 32 = result (inputs m.core)

def Correct (f : FunctionObject) (ir : Expr) : Prop :=
  CorrectOn f (fun _ => True) (fun xs => ir.eval xs)

end Silmaril.X86.PureLeaf.Canonical
