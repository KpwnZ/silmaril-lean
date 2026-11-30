module

public import Silmaril.X86.SqliteGetters.Guarded.Stock35401.Defs

/-! # Instruction recipes from the two stock ELFs

Each physical listing starts at byte zero. The two paths differ only at
the conditional edge. The checker compares each slice with the actual
ELF body through the Open9 decoder.
-/

@[expose] public section

namespace Silmaril.X86.SqliteGetters.Guarded.Stock35401

open Ext (Narrow)

abbrev Listing := List (Nat × Instr)

def Listing.path (listing : Listing) (offset : Nat := 0) : Path :=
  match listing with
  | [] => []
  | (size, instr) :: rest => ⟨offset, size, instr⟩ :: Listing.path rest (offset + size)

def mem (offset : BitVec 32) : Ext.Mem := .ofReg .rdi none offset

def zero : Nat × Instr := (2, base (.alu .d .xor (.reg .rax) .rax))
def one : Nat × Instr := (5, base (.movI32 .rax 1))
def testPtr : Nat × Instr := (3, base (.test .q (.reg .rdi) .rdi))
def je (rel : BitVec 8) : Nat × Instr := (2, base (.jcc8 .e rel))
def nearRet : Nat × Instr := (1, ret)

def movx (size : Nat) (signed : Bool) (width : Narrow) (offset : BitVec 32) : Nat × Instr :=
  (size, base (.movx signed .d width .rax (.mem (mem offset))))

def mov32 (size : Nat) (dst : Reg) (offset : BitVec 32) : Nat × Instr :=
  (size, base (.load .d dst (mem offset)))

def shr8 (bits : BitVec 8) : Nat × Instr :=
  (3, .ext8 (.new (.shift .shr (.reg (.low .rax)) (.imm bits))))

def shr32 (bits : BitVec 8) : Nat × Instr :=
  (3, base (.shift .d .shr (.reg .rax) (.imm bits)))

def mask (bits : BitVec 8) : Nat × Instr :=
  (3, base (.aluI8 .d .and (.reg .rax) bits))

def cmpState : Nat × Instr := (7, base (.cmpI8 (.mem (mem 199)) 2))
def sete : Nat × Instr := (3, base (.setcc .e (.reg .rax)))
def signCount : Nat × Instr := movx 4 true .w 32

def bitfield (cc : Compiler) (nullValue : Nat × Instr) (shift bits : BitVec 8) : Listing :=
  match cc with
  | .gcc => [nullValue, testPtr, je 13, movx 7 false .b 200, shr8 shift, mask bits, nearRet]
  | .clang => [testPtr, je 13, mov32 6 .rax 200, shr32 shift, mask bits, nearRet, nullValue, nearRet]

def Query.listing (query : Query) (cc : Compiler) : Listing :=
  match query, cc with
  | .stmtReadonly, cc => bitfield cc one 6 1
  | .stmtIsExplain, cc => bitfield cc zero 2 3
  | .stmtBusy, .gcc => [zero, testPtr, je 12, zero, cmpState, sete, nearRet]
  | .stmtBusy, .clang => [zero, testPtr, je 10, cmpState, sete, nearRet]
  | .bindParameterCount, .gcc => [zero, testPtr, je 4, signCount, nearRet]
  | .bindParameterCount, .clang => [testPtr, je 5, signCount, nearRet, zero, nearRet]
  | .valueSubtype, _ =>
    [zero, (4, base (.testI8 (.mem (mem 21)) 8)), je 4, movx 4 false .b 23, nearRet]
  | .valueFromBind, .gcc => [movx 4 false .b 20, shr8 6, mask 1, nearRet]
  | .valueFromBind, .clang => [mov32 3 .rax 20, shr32 6, mask 1, nearRet]
  | .valueNoChange, .gcc =>
    [movx 4 false .w 20, (2, base (.unary .d .not (.reg .rax))),
      (4, .new (.test16A 0x0401)), sete, (3, base (.movx false .d .b .rax (.reg .rax))), nearRet]
  | .valueNoChange, .clang =>
    [mov32 3 .rcx 20, (2, base (.unary .d .not (.reg .rcx))), zero,
      (6, .new (.testI .d (.reg .rcx) 0x0401)), sete, nearRet]

def Query.path (query : Query) (cc : Compiler) (taken : Bool) : Path :=
  let lines := (query.listing cc).path
  let jump := fun head target => lines.take head ++ lines.drop target
  match query, cc, taken with
  | .stmtReadonly, .gcc, true | .stmtIsExplain, .gcc, true | .stmtBusy, .gcc, true =>
    jump 3 6
  | .stmtReadonly, .clang, true | .stmtIsExplain, .clang, true => jump 2 6
  | .stmtReadonly, .clang, false | .stmtIsExplain, .clang, false => lines.take 6
  | .stmtBusy, .clang, true => jump 3 5
  | .bindParameterCount, .gcc, true | .valueSubtype, _, true => jump 3 4
  | .bindParameterCount, .clang, true => jump 2 4
  | .bindParameterCount, .clang, false => lines.take 4
  | _, _, _ => lines

def Query.check (query : Query) (cc : Compiler) (maxReads : Nat) (body : Body) : Bool :=
  let listing := query.listing cc
  decide ((listing.map Prod.fst).sum = body.bytes.length) &&
    (query.path cc false).check maxReads body && (query.path cc true).check maxReads body

end Silmaril.X86.SqliteGetters.Guarded.Stock35401
