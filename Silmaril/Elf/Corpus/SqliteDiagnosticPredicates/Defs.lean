module

public import Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Slices
public import Silmaril.Elf.Corpus.SqliteDiagnosticB.Defs
public import Silmaril.X86.PureLeaf.Listing.Defs

/-! The GCC and Clang instruction streams and their shared predicate evaluators. -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteDiagnosticPredicates

open Silmaril.X86
open Silmaril.X86.PureLeaf.Listing (Entry)
open Silmaril.X86.PureLeaf (FunctionObject EntryMapped CallReady finishRegisters)
open Silmaril.X86.PureLeaf.CFG (FirstReturn nearRet)

namespace Instructions

abbrev baseI (i : Ext.Instr) : Ext9.Instr := .ext8 (.base i)
abbrev xorEax := baseI (.alu .d .xor (.reg .rax) .rax)
abbrev testEdi := baseI (.test .d (.reg .rdi) .rdi)
abbrev compareImm (r : Reg) (i : BitVec 8) := baseI (.aluI8 .d .cmp (.reg r) i)
abbrev setByte (c : Ext.Cond) (r : Reg) := baseI (.setcc c (.reg r))
abbrev branchRel (c : Ext.Cond) (d : BitVec 8) := baseI (.jcc8 c d)
abbrev leaEax (d : BitVec 32) := baseI (.lea .d .rax ⟨.reg .rdi, none, d, by decide⟩)
abbrev oneEax := baseI (.movI32 .rax 1#32)
abbrev maskLea := baseI (.lea .d .rcx ⟨.reg .rdi, none, 0xffffffca#32, by decide⟩)
abbrev addDil := Ext9.Instr.ext8 (.new (.aluI .add (.reg (.low .rdi)) 0xca#8))
abbrev shiftEax := baseI (.shift .d .shl (.reg .rax) .cl)
abbrev shiftEcx := baseI (.shift .d .shl (.reg .rcx) (.imm 7#8))
abbrev bsrRdi := Ext9.Instr.new (.bsr .q .rax (.reg .rdi))
abbrev xorClz := baseI (.aluI8 .d .xor (.reg .rax) 63#8)

end Instructions

open Instructions

def fatalGccCode : List Entry :=
  [⟨0, 3, leaEax 0xfffffffb#32⟩, ⟨3, 3, compareImm .rax 1#8⟩, ⟨6, 3, setByte .a .rdx⟩,
   ⟨9, 2, xorEax⟩, ⟨11, 2, testEdi⟩, ⟨13, 3, setByte .ne .rax⟩,
   ⟨16, 2, baseI (.alu .d .and (.reg .rax) .rdx)⟩, ⟨18, 1, nearRet⟩]

def fatalClangCode : List Entry :=
  [⟨0, 2, xorEax⟩, ⟨2, 2, testEdi⟩, ⟨4, 2, branchRel .e 13#8⟩,
   ⟨6, 3, compareImm .rdi 5#8⟩, ⟨9, 2, branchRel .e 8#8⟩, ⟨11, 2, xorEax⟩,
   ⟨13, 3, compareImm .rdi 6#8⟩, ⟨16, 3, setByte .ne .rax⟩, ⟨19, 1, nearRet⟩]

def allowedGccCode : List Entry :=
  [⟨0, 2, xorEax⟩, ⟨2, 3, compareImm .rdi 58#8⟩, ⟨5, 2, branchRel .g 30#8⟩,
   ⟨7, 5, oneEax⟩, ⟨12, 3, compareImm .rdi 53#8⟩, ⟨15, 2, branchRel .g 20#8⟩,
   ⟨17, 3, leaEax 0xffffffce#32⟩, ⟨20, 3, compareImm .rax 1#8⟩,
   ⟨23, 3, setByte .be .rax⟩, ⟨26, 3, compareImm .rdi 45#8⟩, ⟨29, 3, setByte .e .rdx⟩,
   ⟨32, 2, baseI (.alu .d .or (.reg .rax) .rdx)⟩,
   ⟨34, 3, baseI (.movx false .d .b .rax (.reg .rax))⟩, ⟨37, 1, nearRet⟩]

def allowedClangCode : List Entry :=
  [⟨0, 2, xorEax⟩, ⟨2, 3, compareImm .rdi 58#8⟩, ⟨5, 2, branchRel .g 32#8⟩,
   ⟨7, 5, oneEax⟩, ⟨12, 3, compareImm .rdi 53#8⟩, ⟨15, 2, branchRel .g 22#8⟩,
   ⟨17, 2, baseI (.mov .d (.reg .rax) .rdi)⟩,
   ⟨19, 3, baseI (.aluI8 .d .and (.reg .rax) 0xfe#8)⟩, ⟨22, 3, compareImm .rax 50#8⟩,
   ⟨25, 3, setByte .e .rax⟩, ⟨28, 3, compareImm .rdi 45#8⟩, ⟨31, 3, setByte .e .rcx⟩,
   ⟨34, 2, .ext8 (.new (.alu .or (.reg (.low .rcx)) (.low .rax)))⟩,
   ⟨36, 3, baseI (.movx false .d .b .rax (.reg .rcx))⟩, ⟨39, 1, nearRet⟩]

def maskGccCode : List Entry :=
  [⟨0, 3, compareImm .rdi 53#8⟩, ⟨3, 2, branchRel .le 11#8⟩, ⟨5, 3, maskLea⟩,
   ⟨8, 5, baseI (.movI32 .rax 2#32)⟩, ⟨13, 2, shiftEax⟩, ⟨15, 1, nearRet⟩,
   ⟨16, 5, oneEax⟩, ⟨21, 3, compareImm .rdi 50#8⟩, ⟨24, 2, branchRel .e 16#8⟩,
   ⟨26, 3, compareImm .rdi 51#8⟩, ⟨29, 5, baseI (.movI32 .rax 128#32)⟩,
   ⟨34, 5, baseI (.movI32 .rdx 256#32)⟩, ⟨39, 3, baseI (.cmov .d .e .rax (.reg .rdx))⟩,
   ⟨42, 1, nearRet⟩]

def maskClangCode : List Entry :=
  [⟨0, 3, compareImm .rdi 54#8⟩, ⟨3, 2, branchRel .l 14#8⟩, ⟨5, 4, addDil⟩,
   ⟨9, 5, baseI (.movI32 .rax 2#32)⟩, ⟨14, 2, baseI (.mov .d (.reg .rcx) .rdi)⟩,
   ⟨16, 2, shiftEax⟩, ⟨18, 1, nearRet⟩, ⟨19, 2, baseI (.alu .d .xor (.reg .rcx) .rcx)⟩,
   ⟨21, 3, compareImm .rdi 51#8⟩, ⟨24, 3, setByte .e .rcx⟩, ⟨27, 3, shiftEcx⟩,
   ⟨30, 3, baseI (.aluI8 .d .sub (.reg .rcx) 0x80#8)⟩, ⟨33, 3, compareImm .rdi 50#8⟩,
   ⟨36, 5, oneEax⟩, ⟨41, 3, baseI (.cmov .d .ne .rax (.reg .rcx))⟩, ⟨44, 1, nearRet⟩]

theorem fatalGcc_syntax : PureLeaf.Listing.check fatalGccObject fatalGccCode = true := by decide
theorem fatalClang_syntax : PureLeaf.Listing.check fatalClangObject fatalClangCode = true := by decide
theorem allowedGcc_syntax : PureLeaf.Listing.check allowedGccObject allowedGccCode = true := by decide
theorem allowedClang_syntax :
    PureLeaf.Listing.check allowedClangObject allowedClangCode = true := by decide
theorem maskGcc_syntax : PureLeaf.Listing.check maskGccObject maskGccCode = true := by decide
theorem maskClang_syntax : PureLeaf.Listing.check maskClangObject maskClangCode = true := by decide

/-- Both ELF bodies have these instruction bytes. Each object is checked separately. -/
def clzCode : List Entry :=
  [⟨0, 4, bsrRdi⟩, ⟨4, 3, xorClz⟩, ⟨7, 1, nearRet⟩]

theorem clzGcc_syntax : PureLeaf.Listing.check clzGccObject clzCode = true := by decide
theorem clzClang_syntax : PureLeaf.Listing.check clzClangObject clzCode = true := by decide

/-- The two bodies reject exactly the three low-word status codes. -/
def fatalEval (x : BitVec 32) : BitVec 32 :=
  if x == 0#32 || x == 5#32 || x == 6#32 then 0 else 1

/-- A signed interval and the three isolated parser token codes. -/
def allowedEval (x : BitVec 32) : BitVec 32 :=
  if x.sle 58#32 && ((54#32).sle x || x == 50#32 || x == 51#32 || x == 45#32) then 1 else 0

/-- The parser-token domain used by the SQLite caller and debug assertion. -/
def maskDomain (x : BitVec 32) : Prop :=
  x ∈ [45#32, 50#32, 51#32, 54#32, 55#32, 56#32, 57#32, 58#32]

def maskEval (x : BitVec 32) : BitVec 16 :=
  if x.slt 54#32 then
    if x == 50 then 1 else if x == 51 then 256 else 128
  else 2#16 <<< (x.toNat - 54)

/-- Observe AX at the finite first RET for the admitted token. The body preserves
FS base and the GPRs outside its scratch set. RET reads the entry slot and
returns with the caller's memory, RIP from the slot, and RSP advanced by eight. -/
def MaskCorrect (f : FunctionObject) (scratch : List Reg) (spec : BitVec 32 → BitVec 16)
    (bound : Nat) : Prop :=
  ∀ {bias m exit}, EntryMapped f bias m → CallReady m exit →
    maskDomain ((m.core.read .rdi).setWidth 32) →
    ∃ steps s, steps + 1 ≤ bound ∧
      (s.fsBase = m.core.fsBase ∧ ∀ r, r ∉ scratch → s.read r = m.core.read r) ∧
      (s.read .rax).setWidth 16 = spec ((m.core.read .rdi).setWidth 32) ∧
      FirstReturn exit (m.core.read .rsp).toNat steps m (finishRegisters m exit s)

/-- BSR computes a bit index only when its full 64-bit source is nonzero. -/
def clzEval (x : Word) (_ : x ≠ 0#64) : BitVec 32 :=
  BitVec.ofNat 32 (Ext9.bsrIndex x) ^^^ 63#32

/-- Observe EAX after BSR64, XOR32 and the first near RET. Only RET reads data.
The pre-return state preserves FS base and every GPR other than RAX. -/
def ClzCorrect (f : FunctionObject) (spec : (x : Word) → x ≠ 0#64 → BitVec 32) : Prop :=
  ∀ {bias m exit}, EntryMapped f bias m → CallReady m exit →
    ∀ nonzero : m.core.read .rdi ≠ 0#64,
    ∃ s, (s.fsBase = m.core.fsBase ∧ ∀ r, r ≠ .rax → s.read r = m.core.read r) ∧
      (s.read .rax).setWidth 32 = spec (m.core.read .rdi) nonzero ∧
      FirstReturn exit (m.core.read .rsp).toNat 2 m (finishRegisters m exit s)

end Silmaril.Elf.Corpus.SqliteDiagnosticPredicates
