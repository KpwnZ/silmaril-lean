module

public import Silmaril.X86.PureLeaf.CFG.Contract.Defs

/-! Exact instruction listings for Open9 register-only leaf certificates. -/

@[expose] public section

namespace Silmaril.X86.PureLeaf.Listing

structure Entry where
  offset : Nat
  length : Nat
  instruction : Ext9.Instr

def Entry.bytes (e : Entry) (f : FunctionObject) : List Byte :=
  (f.body.drop e.offset).take e.length

def Entry.check (e : Entry) (f : FunctionObject) : Bool :=
  decide (0 < e.length ∧ e.offset + e.length ≤ f.body.length ∧
    Open9.decode (e.bytes f) = some (e.instruction, e.length))

def covers (size : Nat) : Nat → List Entry → Bool
  | cursor, [] => cursor == size
  | cursor, e :: rest => (cursor == e.offset) && covers size (e.offset + e.length) rest

/-- Check the complete, contiguous syntax before reasoning about control flow,
effects, or the return value. Each entry consumes exactly its listed bytes. -/
def check (f : FunctionObject) (code : List Entry) : Bool :=
  (f.abi == .sysv64) && (f.entryOffset == 0) && f.relocationOffsets.isEmpty &&
    (!code.isEmpty) && covers f.body.length 0 code && code.all (·.check f)

def base (f : FunctionObject) (bias : Nat) : Word :=
  BitVec.ofNat 64 (f.atBias bias).base

end Silmaril.X86.PureLeaf.Listing
