module

public import Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Slices
public import Silmaril.Elf.Corpus.SqliteDiagnosticB.Defs
public import Silmaril.X86.PureLeaf.Listing.Defs

/-! The GCC and Clang instruction streams and their shared predicate evaluators. -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteDiagnosticPredicates

open Silmaril.X86
open Silmaril.X86.PureLeaf.Listing (Entry)
open Silmaril.X86.PureLeaf.CFG (nearRet)

namespace Instructions

abbrev baseI (i : Ext.Instr) : Ext9.Instr := .ext8 (.base i)
abbrev xorEax := baseI (.alu .d .xor (.reg .rax) .rax)
abbrev testEdi := baseI (.test .d (.reg .rdi) .rdi)
abbrev compareImm (r : Reg) (i : BitVec 8) := baseI (.aluI8 .d .cmp (.reg r) i)
abbrev setByte (c : Ext.Cond) (r : Reg) := baseI (.setcc c (.reg r))
abbrev branchRel (c : Ext.Cond) (d : BitVec 8) := baseI (.jcc8 c d)
abbrev leaEax (d : BitVec 32) := baseI (.lea .d .rax ⟨.reg .rdi, none, d, by decide⟩)
abbrev oneEax := baseI (.movI32 .rax 1#32)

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

theorem fatalGcc_syntax : PureLeaf.Listing.check fatalGccObject fatalGccCode = true := by decide
theorem fatalClang_syntax : PureLeaf.Listing.check fatalClangObject fatalClangCode = true := by decide
theorem allowedGcc_syntax : PureLeaf.Listing.check allowedGccObject allowedGccCode = true := by decide
theorem allowedClang_syntax :
    PureLeaf.Listing.check allowedClangObject allowedClangCode = true := by decide

/-- The two bodies reject exactly the three low-word status codes. -/
def fatalEval (x : BitVec 32) : BitVec 32 :=
  if x == 0#32 || x == 5#32 || x == 6#32 then 0 else 1

/-- A signed interval and the three isolated parser token codes. -/
def allowedEval (x : BitVec 32) : BitVec 32 :=
  if x.sle 58#32 && ((54#32).sle x || x == 50#32 || x == 51#32 || x == 45#32) then 1 else 0

end Silmaril.Elf.Corpus.SqliteDiagnosticPredicates
