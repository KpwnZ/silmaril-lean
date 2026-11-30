module

public import Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Defs
import Silmaril.X86.PureLeaf.Listing.Thms
import Silmaril.X86.Ext.Lemmas
public meta import Lean.Elab.Tactic
import Init.Omega

/-! Every machine step consumes an entry from an already checked listing. -/

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteDiagnosticPredicates

open Silmaril.Elf.Corpus.SqliteDiagnosticPredicates
open Silmaril.Elf.Corpus.SqliteDiagnosticB (Correct)
open Silmaril.X86
open Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Instructions
open Silmaril.X86.PureLeaf (finishRegisters)
open Silmaril.X86.PureLeaf.CFG (FirstReturn)
open Silmaril.X86.PureLeaf.Listing

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false


open Silmaril.Process (Memory)

private def tick (s : State) (n : Nat) : State :=
  { s with rip := s.rip + BitVec.ofNat 64 n }

private def low32 (s : State) (r : Reg) : BitVec 32 := (s.read r).setWidth 32

private def mov32 (s : State) (dst : Reg) (value : BitVec 32) (n : Nat) : State :=
  Ext.Sz.d.write (tick s n) dst value

private def flags32 (s : State) (f : Flags) (n : Nat) : State := { tick s n with flags := f }

private def binary32 (s : State) (op : AluOp) (dst : Reg) (value : BitVec 32) (n : Nat) : State :=
  { mov32 s dst (Ext.AluOp.resultN op (low32 s dst) value) n with
    flags := Ext.AluOp.flagsN op (low32 s dst) value }

private def byte (v : Bool) : BitVec 8 := if v then 1 else 0

private theorem exec_lea32 (s : State) (mem : Memory) (dst : Reg) (d : BitVec 32) :
    Ext9.exec (baseI (.lea .d dst ⟨.reg .rdi, none, d, by decide⟩)) s mem 3 =
      .ok (mov32 s dst (low32 s .rdi + d) 3) mem := by
  simp [baseI, Ext9.exec, Ext.exec, Ext.retire, Ext.Mem.addr, mov32, tick, low32,
    Ext.Sz.write, State.write, BitVec.setWidth_add]
  have trim : (d.signExtend 64).setWidth 32 = d := by
    calc
      _ = (d.signExtend 64).signExtend 32 :=
        (BitVec.signExtend_eq_setWidth_of_le _ (by decide)).symm
      _ = BitVec.ofInt 32 (d.signExtend 64).toInt := rfl
      _ = d := by rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.ofInt_toInt]
  rw [trim]

private theorem exec_lea (s : State) (mem : Memory) (d : BitVec 32) :
    Ext9.exec (leaEax d) s mem 3 = .ok (mov32 s .rax (low32 s .rdi + d) 3) mem :=
  exec_lea32 s mem .rax d

private theorem exec_movImm (s : State) (mem : Memory) (r : Reg) (v : BitVec 32) :
    Ext9.exec (baseI (.movI32 r v)) s mem 5 = .ok (mov32 s r v 5) mem := rfl

private def shift32 (s : State) (dst : Reg) (count : Ext.Count) (n : Nat) : State :=
  let value := low32 s dst
  let bits := (count.raw s).toNat % 32
  { mov32 s dst (Ext.ShiftOp.result .shl value bits) n with
    flags := Ext.ShiftOp.flags .shl value bits s.flags }

private theorem exec_shift (s : State) (mem : Memory) (dst : Reg) (c : Ext.Count) (n : Nat) :
    Ext9.exec (baseI (.shift .d .shl (.reg dst) c)) s mem n = .ok (shift32 s dst c n) mem :=
  rfl

private def shiftMaskState (s : State) (result : BitVec 16) : State :=
  { mov32 s .rax (result.setWidth 32) 2 with
    flags := Ext.ShiftOp.flags .shl (low32 s .rax) ((Ext.Count.cl.raw s).toNat % 32) s.flags }

private def addDilState (s : State) : State :=
  let old := (s.read .rdi).setWidth 8
  { Ext.writeByte (tick s 4) .rdi (old + 0xca#8) with
    flags := Ext.addFlagsN old 0xca#8 }

private theorem exec_addDil (s : State) (mem : Memory) :
    Ext9.exec addDil s mem 4 = .ok (addDilState s) mem := rfl

private theorem exec_cmov (s : State) (mem : Memory) (c : Ext.Cond) (src : Reg) (b : Bool)
    (h : c.eval s.flags = some b) :
    Ext9.exec (baseI (.cmov .d c .rax (.reg src))) s mem 3 =
      .ok (mov32 s .rax (if b then low32 s src else low32 s .rax) 3) mem := by
  simp [baseI, Ext9.exec, Ext.exec, Ext.readRM, Ext.retire, h, mov32, tick, low32, Ext.Sz.read]
  rfl

private theorem exec_cmp (s : State) (mem : Memory) (r : Reg) (v : BitVec 8) :
    Ext9.exec (compareImm r v) s mem 3 =
      .ok (flags32 s (Ext.subFlagsN (low32 s r) (v.signExtend 32)) 3) mem := rfl

private theorem exec_xor (s : State) (mem : Memory) :
    Ext9.exec xorEax s mem 2 = .ok (binary32 s .xor .rax (low32 s .rax) 2) mem := rfl

private theorem exec_xorEcx (s : State) (mem : Memory) :
    Ext9.exec (baseI (.alu .d .xor (.reg .rcx) .rcx)) s mem 2 =
      .ok (binary32 s .xor .rcx (low32 s .rcx) 2) mem := rfl

private theorem exec_xorClz (s : State) (mem : Memory) :
    Ext9.exec xorClz s mem 3 = .ok (binary32 s .xor .rax 63#32 3) mem := rfl

private theorem exec_subEcx (s : State) (mem : Memory) :
    Ext9.exec (baseI (.aluI8 .d .sub (.reg .rcx) 0x80#8)) s mem 3 =
      .ok (binary32 s .sub .rcx 0xffffff80#32 3) mem := rfl

private theorem exec_and (s : State) (mem : Memory) (dst src : Reg) :
    Ext9.exec (baseI (.alu .d .and (.reg dst) src)) s mem 2 =
      .ok (binary32 s .and dst (low32 s src) 2) mem := rfl

private theorem exec_or (s : State) (mem : Memory) (dst src : Reg) :
    Ext9.exec (baseI (.alu .d .or (.reg dst) src)) s mem 2 =
      .ok (binary32 s .or dst (low32 s src) 2) mem := rfl

private theorem exec_andImm (s : State) (mem : Memory) (dst : Reg) (i : BitVec 8) :
    Ext9.exec (baseI (.aluI8 .d .and (.reg dst) i)) s mem 3 =
      .ok (binary32 s .and dst (i.signExtend 32) 3) mem := rfl

private theorem exec_mov (s : State) (mem : Memory) (dst src : Reg) :
    Ext9.exec (baseI (.mov .d (.reg dst) src)) s mem 2 =
      .ok (mov32 s dst (low32 s src) 2) mem := rfl

private theorem exec_one (s : State) (mem : Memory) :
    Ext9.exec oneEax s mem 5 = .ok (mov32 s .rax 1 5) mem := rfl

private theorem exec_test (s : State) (mem : Memory) :
    Ext9.exec testEdi s mem 2 =
      .ok (flags32 s (Ext.logicFlagsN (low32 s .rdi)) 2) mem := by
  change Ext.Result.ok (flags32 s (Ext.logicFlagsN (low32 s .rdi &&& low32 s .rdi)) 2) mem = _
  rw [BitVec.and_self]

private theorem exec_set (s : State) (mem : Memory) (c : Ext.Cond) (r : Reg) (b : Bool)
    (h : c.eval s.flags = some b) :
    Ext9.exec (setByte c r) s mem 3 = .ok (Ext.writeByte (tick s 3) r (byte b)) mem := by
  simp [setByte, baseI, Ext9.exec, Ext.exec, Ext.writeRM8, Ext.retire, h, tick, byte,
    Ext.writeByte, State.write]

private theorem exec_branch (s : State) (mem : Memory) (c : Ext.Cond) (rel : BitVec 8)
    (b : Bool) (h : c.eval s.flags = some b) :
    Ext9.exec (branchRel c rel) s mem 2 =
      .ok { s with rip := s.rip + 2#64 + (if b then rel.signExtend 64 else 0) } mem := by
  cases b <;> simp [branchRel, baseI, Ext9.exec, Ext.exec, h]

private theorem exec_movzx (s : State) (mem : Memory) (src : Reg) :
    Ext9.exec (baseI (.movx false .d .b .rax (.reg src))) s mem 3 =
      .ok (mov32 s .rax ((s.read src).setWidth 8 |>.setWidth 32) 3) mem := rfl

private theorem exec_orByte (s : State) (mem : Memory) :
    Ext9.exec (.ext8 (.new (.alu .or (.reg (.low .rcx)) (.low .rax)))) s mem 2 =
      .ok { Ext.writeByte (tick s 2) .rcx ((s.read .rcx).setWidth 8 |||
          (s.read .rax).setWidth 8) with
        flags := Ext.logicFlagsN ((s.read .rcx).setWidth 8 ||| (s.read .rax).setWidth 8) } mem := rfl

private theorem tick_rip (s : State) (n : Nat) :
    (tick s n).rip = s.rip + BitVec.ofNat 64 n := rfl

private theorem mov32_rip (s : State) (r : Reg) (v : BitVec 32) (n : Nat) :
    (mov32 s r v n).rip = s.rip + BitVec.ofNat 64 n := rfl

private theorem flags32_rip (s : State) (f : Flags) (n : Nat) :
    (flags32 s f n).rip = s.rip + BitVec.ofNat 64 n := rfl

private theorem binary32_rip (s : State) (op : AluOp) (r : Reg) (v : BitVec 32) (n : Nat) :
    (binary32 s op r v n).rip = s.rip + BitVec.ofNat 64 n := rfl

private theorem byte_rip (s : State) (r : Reg) (v : BitVec 8) :
    (Ext.writeByte s r v).rip = s.rip := rfl

private theorem addDil_rip (s : State) : (addDilState s).rip = s.rip + 4#64 := rfl

private theorem shift_rip (s : State) (r : Reg) (c : Ext.Count) (n : Nat) :
    (shift32 s r c n).rip = s.rip + BitVec.ofNat 64 n := rfl

private theorem shiftMask_rip (s : State) (v : BitVec 16) :
    (shiftMaskState s v).rip = s.rip + 2#64 := rfl

local macro "instruction_pc" pc:ident index:num : tactic =>
  if index.getNat = 0 then
    `(tactic| exact ($pc:term).trans (BitVec.add_zero _).symm)
  else
    `(tactic| (simp only [tick_rip, mov32_rip, flags32_rip, binary32_rip, byte_rip, addDil_rip,
      shift_rip, shiftMask_rip,
      ($pc:term), BitVec.add_zero, BitVec.add_assoc] <;> rfl))

local macro "advance_with" syntaxProof:ident code:ident index:num remaining:num image:ident pc:ident
    "by" body:tacticSeq : tactic =>
  `(tactic|
    (refine Silmaril.X86.PureLeaf.Listing.next (e := $code[$index]'(by decide))
      (n := $remaining) $syntaxProof (List.getElem_mem (l := $code) (n := $index) (by decide))
      $image ?entryPc (by exact id) (by rfl) (by $body) ?_
     case entryPc => instruction_pc $pc $index))

-- At RET the current core fixes the existential pre-return state.
open Lean Elab Tactic Meta in
local elab "return_at" syntaxProof:ident code:ident index:num initial:ident image:ident pc:ident
    call:ident : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOfArity ``FirstReturn 5 do
    throwError "expected a first-return goal"
  let final := target.getArg! 4
  unless final.isAppOfArity ``finishRegisters 3 do
    throwError "expected the caller frame"
  let witness := final.getArg! 2
  unless witness.isMVar do throwError "expected an unassigned pre-return state"
  let current ← whnf (target.getArg! 3)
  unless current.isAppOfArity ``MState.mk 2 do throwError "expected a machine state constructor"
  witness.mvarId!.assign (current.getArg! 0)
  evalTactic (← `(tactic| refine Silmaril.X86.PureLeaf.Listing.ret (initial := $initial) (e := $code[$index]'(by decide))
    $syntaxProof (List.getElem_mem (l := $code) (n := $index) (by decide)) rfl $image (by instruction_pc $pc $index) $call
    (by simp [State.read, State.write, Silmaril.Machine.RegisterFile.write,
      mov32, flags32, binary32, addDilState, shift32, shiftMaskState, tick, Ext.Sz.write, Ext8.BReg.write,
      Ext.writeByte])))

local macro "prove_frame" : tactic =>
  `(tactic| (refine ⟨rfl, ?_⟩ <;> (intro reg hax hcx hdx) <;>
    simp [State.read, State.write, Silmaril.Machine.RegisterFile.write,
      mov32, flags32, binary32, tick, Ext.Sz.write, Ext8.BReg.write, Ext.writeByte, hax, hcx, hdx]))

local macro "advance" syntaxProof:ident code:ident index:num remaining:num image:ident pc:ident
    "using" op:term : tactic =>
  `(tactic| advance_with $syntaxProof $code $index $remaining $image $pc by exact $op)

private theorem lowPair (z : BitVec 32) : z.ule 1#32 = (z == 0#32 || z == 1#32) := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ule_eq_decide, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    ← BitVec.toNat_inj]
  change z.toNat ≤ 1 ↔ z.toNat = 0 ∨ z.toNat = 1
  omega

private theorem statusPair (x : BitVec 32) :
    (x + 0xfffffffb#32).ule 1#32 = (x == 5#32 || x == 6#32) := by
  rw [show 0xfffffffb#32 = -5#32 from rfl, BitVec.add_neg_eq_sub, lowPair]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq, BitVec.sub_eq_iff_eq_add]
  rfl

private theorem tokenPairGcc (x : BitVec 32) :
    (x + 0xffffffce#32).ule 1#32 = (x == 50#32 || x == 51#32) := by
  rw [show 0xffffffce#32 = -50#32 from rfl, BitVec.add_neg_eq_sub, lowPair]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq, BitVec.sub_eq_iff_eq_add]
  rfl

private theorem tokenPairClang (x : BitVec 32) :
    (x &&& 0xfffffffe#32 == 50#32) = (x == 50#32 || x == 51#32) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.or_eq_true]
  constructor
  · intro mask
    have parts : x = (x &&& 0xfffffffe#32) ||| (x &&& 1#32) := by
      rw [← BitVec.and_or_distrib_left]
      exact BitVec.and_allOnes.symm
    have low := BitVec.and_one_eq_setWidth_ofBool_getLsbD (x := x)
    cases bit : x.getLsbD 0
    · left
      rw [mask, low, bit] at parts
      exact parts
    · right
      rw [mask, low, bit] at parts
      exact parts
  · rintro (rfl | rfl) <;> decide

theorem fatalGcc_validates : Correct fatalGccObject (fun _ => True) fatalEval 8 := by
  intro bias m exit mapped call _
  have pc := mapped.rip
  have image := loaded mapped
  refine ⟨7, ?result, by decide, ?frame, ?value, ?trace⟩
  case trace =>
    advance fatalGcc_syntax fatalGccCode 0 6 image pc using exec_lea _ _ _
    advance fatalGcc_syntax fatalGccCode 1 5 image pc using exec_cmp _ _ _ _
    advance_with fatalGcc_syntax fatalGccCode 2 4 image pc by
      exact exec_set _ _ _ _ _ (Ext.eval_subFlagsN _ _ .a)
    advance fatalGcc_syntax fatalGccCode 3 3 image pc using exec_xor _ _
    advance fatalGcc_syntax fatalGccCode 4 2 image pc using exec_test _ _
    advance_with fatalGcc_syntax fatalGccCode 5 1 image pc by
      exact exec_set _ _ _ _ _ rfl
    advance fatalGcc_syntax fatalGccCode 6 0 image pc using exec_and _ _ _ _
    return_at fatalGcc_syntax fatalGccCode 7 m image pc call
  case frame =>
    simp only [mov32, flags32, binary32, tick]
    prove_frame
  case value =>
    simp [mov32, flags32, binary32, tick, low32, byte, fatalEval, Ext.Sz.write,
      State.read, State.write, Silmaril.Machine.RegisterFile.write,
      Ext.writeByte, Ext.AluOp.resultN, Ext.Cond.afterCmp, Ext.isZeroN]
    let x := (m.core.regs .rdi).setWidth 32
    change (BitVec.setWidth 32 (if x = 0 then 0#8 else 1#8)) &&&
      ((m.core.regs .rdx).setWidth 32 &&& 0xffffff00#32 |||
        BitVec.setWidth 32 (if (x + 0xfffffffb#32).ule 1#32 = false then 1#8 else 0#8)) =
      (if (x = 0 ∨ x = 5) ∨ x = 6 then 0#32 else 1#32)
    rw [statusPair]
    have low : 1#32 &&& ((m.core.regs .rdx).setWidth 32 &&& 0xffffff00#32) = 0 := by
      rw [← BitVec.and_assoc, BitVec.and_comm (1#32), BitVec.and_assoc]
      exact BitVec.and_zero
    by_cases h0 : x = 0#32 <;> by_cases h5 : x = 5#32 <;> by_cases h6 : x = 6#32 <;>
      simp [h0, h5, h6, BitVec.and_or_distrib_left, low]

theorem fatalClang_validates : Correct fatalClangObject (fun _ => True) fatalEval 9 := by
  intro bias m exit mapped call _
  have pc := mapped.rip
  have image := loaded mapped
  let x := (m.core.regs .rdi).setWidth 32
  by_cases h0 : x = 0#32
  · refine ⟨3, ?result1, by decide, ?frame1, ?value1, ?trace1⟩
    case trace1 =>
      advance fatalClang_syntax fatalClangCode 0 2 image pc using exec_xor _ _
      advance fatalClang_syntax fatalClangCode 1 1 image pc using exec_test _ _
      advance_with fatalClang_syntax fatalClangCode 2 0 image pc by
        refine exec_branch _ _ _ _ true ?_
        change some (x == 0#32) = some true
        simp [h0]
      return_at fatalClang_syntax fatalClangCode 8 m image pc call
    case frame1 => prove_frame
    case value1 =>
      simp [State.read, State.write, Silmaril.Machine.RegisterFile.write, Ext.Sz.write,
        mov32, flags32, binary32, tick, low32, Ext.AluOp.resultN]
      change 0#32 = fatalEval x
      simp [fatalEval, h0]
  · by_cases h5 : x = 5#32
    · refine ⟨5, ?result2, by decide, ?frame2, ?value2, ?trace2⟩
      case trace2 =>
        advance fatalClang_syntax fatalClangCode 0 4 image pc using exec_xor _ _
        advance fatalClang_syntax fatalClangCode 1 3 image pc using exec_test _ _
        advance_with fatalClang_syntax fatalClangCode 2 2 image pc by
          refine exec_branch _ _ _ _ false ?_
          change some (x == 0#32) = some false
          simp [h0]
        advance fatalClang_syntax fatalClangCode 3 1 image pc using exec_cmp _ _ _ _
        advance_with fatalClang_syntax fatalClangCode 4 0 image pc by
          refine exec_branch _ _ _ _ true ?_
          change Ext.Cond.e.eval (Ext.subFlagsN x 5#32) = some true
          simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, h5]
        return_at fatalClang_syntax fatalClangCode 8 m image pc call
      case frame2 => prove_frame
      case value2 =>
        simp [State.read, State.write, Silmaril.Machine.RegisterFile.write, Ext.Sz.write,
          mov32, flags32, binary32, tick, low32, Ext.AluOp.resultN]
        change 0#32 = fatalEval x
        simp [fatalEval, h5]
    · refine ⟨8, ?result3, by decide, ?frame3, ?value3, ?trace3⟩
      case trace3 =>
        advance fatalClang_syntax fatalClangCode 0 7 image pc using exec_xor _ _
        advance fatalClang_syntax fatalClangCode 1 6 image pc using exec_test _ _
        advance_with fatalClang_syntax fatalClangCode 2 5 image pc by
          refine exec_branch _ _ _ _ false ?_
          change some (x == 0#32) = some false
          simp [h0]
        advance fatalClang_syntax fatalClangCode 3 4 image pc using exec_cmp _ _ _ _
        advance_with fatalClang_syntax fatalClangCode 4 3 image pc by
          refine exec_branch _ _ _ _ false ?_
          change Ext.Cond.e.eval (Ext.subFlagsN x 5#32) = some false
          simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, h5]
        advance fatalClang_syntax fatalClangCode 5 2 image pc using exec_xor _ _
        advance fatalClang_syntax fatalClangCode 6 1 image pc using exec_cmp _ _ _ _
        advance_with fatalClang_syntax fatalClangCode 7 0 image pc by
          exact exec_set _ _ _ _ _ (Ext.eval_subFlagsN _ _ .ne)
        return_at fatalClang_syntax fatalClangCode 8 m image pc call
      case frame3 => prove_frame
      case value3 =>
        simp [State.read, State.write, Silmaril.Machine.RegisterFile.write, Ext.Sz.write,
          mov32, flags32, binary32, tick, low32, Ext.AluOp.resultN, Ext.writeByte,
          Ext.Cond.afterCmp, byte]
        change (BitVec.setWidth 32 (if x = 6#32 then 0#8 else 1#8)) = fatalEval x
        by_cases h6 : x = 6#32 <;> simp [fatalEval, h0, h5, h6]

private theorem signedFloor (x : BitVec 32) : (54#32).sle x = !x.sle 53#32 := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.sle_eq_decide]
  change 54 ≤ x.toInt ↔ 53 < x.toInt
  omega

local macro "finish_value" : tactic =>
  `(tactic| simp [State.read, State.write, Silmaril.Machine.RegisterFile.write, Ext.Sz.write,
    mov32, flags32, binary32, tick, low32, Ext.AluOp.resultN, Ext.writeByte,
    Ext.Cond.afterCmp, byte, BitVec.setWidth_and, BitVec.setWidth_or])

private theorem byteOr (a b : Bool) :
    (byte a ||| byte b).setWidth 32 = (if a || b then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem allowedGcc_validates : Correct allowedGccObject (fun _ => True) allowedEval 14 := by
  intro bias m exit mapped call _
  have pc := mapped.rip
  have image := loaded mapped
  let x := (m.core.regs .rdi).setWidth 32
  cases hi : x.sle 58#32
  · refine ⟨3, ?result1, by decide, ?frame1, ?value1, ?trace1⟩
    case trace1 =>
      advance allowedGcc_syntax allowedGccCode 0 2 image pc using exec_xor _ _
      advance allowedGcc_syntax allowedGccCode 1 1 image pc using exec_cmp _ _ _ _
      advance_with allowedGcc_syntax allowedGccCode 2 0 image pc by
        refine exec_branch _ _ _ _ true ?_
        change Ext.Cond.g.eval (Ext.subFlagsN x 58#32) = some true
        simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, hi]
      return_at allowedGcc_syntax allowedGccCode 13 m image pc call
    case frame1 => prove_frame
    case value1 =>
      finish_value
      change 0#32 = allowedEval x
      simp [allowedEval, hi]
  · cases lo : x.sle 53#32
    · refine ⟨6, ?result2, by decide, ?frame2, ?value2, ?trace2⟩
      case trace2 =>
        advance allowedGcc_syntax allowedGccCode 0 5 image pc using exec_xor _ _
        advance allowedGcc_syntax allowedGccCode 1 4 image pc using exec_cmp _ _ _ _
        advance_with allowedGcc_syntax allowedGccCode 2 3 image pc by
          refine exec_branch _ _ _ _ false ?_
          change Ext.Cond.g.eval (Ext.subFlagsN x 58#32) = some false
          simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, hi]
        advance allowedGcc_syntax allowedGccCode 3 2 image pc using exec_one _ _
        advance allowedGcc_syntax allowedGccCode 4 1 image pc using exec_cmp _ _ _ _
        advance_with allowedGcc_syntax allowedGccCode 5 0 image pc by
          refine exec_branch _ _ _ _ true ?_
          change Ext.Cond.g.eval (Ext.subFlagsN x 53#32) = some true
          simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, lo]
        return_at allowedGcc_syntax allowedGccCode 13 m image pc call
      case frame2 => prove_frame
      case value2 =>
        finish_value
        change 1#32 = allowedEval x
        simp [allowedEval, signedFloor, hi, lo]
    · refine ⟨13, ?result3, by decide, ?frame3, ?value3, ?trace3⟩
      case trace3 =>
        advance allowedGcc_syntax allowedGccCode 0 12 image pc using exec_xor _ _
        advance allowedGcc_syntax allowedGccCode 1 11 image pc using exec_cmp _ _ _ _
        advance_with allowedGcc_syntax allowedGccCode 2 10 image pc by
          refine exec_branch _ _ _ _ false ?_
          change Ext.Cond.g.eval (Ext.subFlagsN x 58#32) = some false
          simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, hi]
        advance allowedGcc_syntax allowedGccCode 3 9 image pc using exec_one _ _
        advance allowedGcc_syntax allowedGccCode 4 8 image pc using exec_cmp _ _ _ _
        advance_with allowedGcc_syntax allowedGccCode 5 7 image pc by
          refine exec_branch _ _ _ _ false ?_
          change Ext.Cond.g.eval (Ext.subFlagsN x 53#32) = some false
          simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, lo]
        advance allowedGcc_syntax allowedGccCode 6 6 image pc using exec_lea _ _ _
        advance allowedGcc_syntax allowedGccCode 7 5 image pc using exec_cmp _ _ _ _
        advance_with allowedGcc_syntax allowedGccCode 8 4 image pc by
          exact exec_set _ _ _ _ _ (Ext.eval_subFlagsN _ _ .be)
        advance allowedGcc_syntax allowedGccCode 9 3 image pc using exec_cmp _ _ _ _
        advance_with allowedGcc_syntax allowedGccCode 10 2 image pc by
          exact exec_set _ _ _ _ _ (Ext.eval_subFlagsN _ _ .e)
        advance allowedGcc_syntax allowedGccCode 11 1 image pc using exec_or _ _ _ _
        advance allowedGcc_syntax allowedGccCode 12 0 image pc using exec_movzx _ _ _
        return_at allowedGcc_syntax allowedGccCode 13 m image pc call
      case frame3 => prove_frame
      case value3 =>
        finish_value
        have combine := byteOr ((x + 0xffffffce#32).ule 1#32) (x == 45#32)
        simp only [byte, BitVec.setWidth_or, beq_iff_eq] at combine
        refine combine.trans ?_
        rw [tokenPairGcc]
        change _ = allowedEval x
        simp [allowedEval, signedFloor, hi, lo]

theorem allowedClang_validates : Correct allowedClangObject (fun _ => True) allowedEval 15 := by
  intro bias m exit mapped call _
  have pc := mapped.rip
  have image := loaded mapped
  let x := (m.core.regs .rdi).setWidth 32
  cases hi : x.sle 58#32
  · refine ⟨3, ?result1, by decide, ?frame1, ?value1, ?trace1⟩
    case trace1 =>
      advance allowedClang_syntax allowedClangCode 0 2 image pc using exec_xor _ _
      advance allowedClang_syntax allowedClangCode 1 1 image pc using exec_cmp _ _ _ _
      advance_with allowedClang_syntax allowedClangCode 2 0 image pc by
        refine exec_branch _ _ _ _ true ?_
        change Ext.Cond.g.eval (Ext.subFlagsN x 58#32) = some true
        simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, hi]
      return_at allowedClang_syntax allowedClangCode 14 m image pc call
    case frame1 => prove_frame
    case value1 =>
      finish_value
      change 0#32 = allowedEval x
      simp [allowedEval, hi]
  · cases lo : x.sle 53#32
    · refine ⟨6, ?result2, by decide, ?frame2, ?value2, ?trace2⟩
      case trace2 =>
        advance allowedClang_syntax allowedClangCode 0 5 image pc using exec_xor _ _
        advance allowedClang_syntax allowedClangCode 1 4 image pc using exec_cmp _ _ _ _
        advance_with allowedClang_syntax allowedClangCode 2 3 image pc by
          refine exec_branch _ _ _ _ false ?_
          change Ext.Cond.g.eval (Ext.subFlagsN x 58#32) = some false
          simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, hi]
        advance allowedClang_syntax allowedClangCode 3 2 image pc using exec_one _ _
        advance allowedClang_syntax allowedClangCode 4 1 image pc using exec_cmp _ _ _ _
        advance_with allowedClang_syntax allowedClangCode 5 0 image pc by
          refine exec_branch _ _ _ _ true ?_
          change Ext.Cond.g.eval (Ext.subFlagsN x 53#32) = some true
          simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, lo]
        return_at allowedClang_syntax allowedClangCode 14 m image pc call
      case frame2 => prove_frame
      case value2 =>
        finish_value
        change 1#32 = allowedEval x
        simp [allowedEval, signedFloor, hi, lo]
    · refine ⟨14, ?result3, by decide, ?frame3, ?value3, ?trace3⟩
      case trace3 =>
        advance allowedClang_syntax allowedClangCode 0 13 image pc using exec_xor _ _
        advance allowedClang_syntax allowedClangCode 1 12 image pc using exec_cmp _ _ _ _
        advance_with allowedClang_syntax allowedClangCode 2 11 image pc by
          refine exec_branch _ _ _ _ false ?_
          change Ext.Cond.g.eval (Ext.subFlagsN x 58#32) = some false
          simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, hi]
        advance allowedClang_syntax allowedClangCode 3 10 image pc using exec_one _ _
        advance allowedClang_syntax allowedClangCode 4 9 image pc using exec_cmp _ _ _ _
        advance_with allowedClang_syntax allowedClangCode 5 8 image pc by
          refine exec_branch _ _ _ _ false ?_
          change Ext.Cond.g.eval (Ext.subFlagsN x 53#32) = some false
          simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, lo]
        advance allowedClang_syntax allowedClangCode 6 7 image pc using exec_mov _ _ _ _
        advance allowedClang_syntax allowedClangCode 7 6 image pc using exec_andImm _ _ _ _
        advance allowedClang_syntax allowedClangCode 8 5 image pc using exec_cmp _ _ _ _
        advance_with allowedClang_syntax allowedClangCode 9 4 image pc by
          exact exec_set _ _ _ _ _ (Ext.eval_subFlagsN _ _ .e)
        advance allowedClang_syntax allowedClangCode 10 3 image pc using exec_cmp _ _ _ _
        advance_with allowedClang_syntax allowedClangCode 11 2 image pc by
          exact exec_set _ _ _ _ _ (Ext.eval_subFlagsN _ _ .e)
        advance allowedClang_syntax allowedClangCode 12 1 image pc using exec_orByte _ _
        advance allowedClang_syntax allowedClangCode 13 0 image pc using exec_movzx _ _ _
        return_at allowedClang_syntax allowedClangCode 14 m image pc call
      case frame3 => prove_frame
      case value3 =>
        finish_value
        have combine := byteOr (x == 45#32) (x &&& 0xfffffffe#32 == 50#32)
        simp only [byte, BitVec.setWidth_or, beq_iff_eq] at combine
        refine combine.trans ?_
        rw [tokenPairClang, Bool.or_comm (x == 45#32)]
        change _ = allowedEval x
        simp [allowedEval, signedFloor, hi, lo]

private theorem mask_split (x : BitVec 32) : x.slt 54#32 = x.sle 53#32 := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.slt_eq_decide, BitVec.sle_eq_decide, decide_eq_true_eq]
  change x.toInt < 54 ↔ x.toInt ≤ 53
  omega

private theorem shiftMask_read (s : State) (v : BitVec 16) :
    ((shiftMaskState s v).read .rax).setWidth 16 = v := by
  calc
    _ = ((v.setWidth 32).setWidth 64).setWidth 16 :=
      congrArg (BitVec.setWidth 16) (Ext.write_d_read (tick s 2) .rax (v.setWidth 32))
    _ = v := by simp

private theorem mask_shift_result (x : BitVec 32) (admit : maskDomain x)
    (hi : x.slt 54#32 = false) :
    Ext.ShiftOp.result .shl (2#32) ((x.setWidth 8 + 0xca#8).toNat % 32) =
      (maskEval x).setWidth 32 := by
  simp only [maskDomain, List.mem_cons, List.not_mem_nil, or_false] at admit
  rcases admit with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    first | (change true = false at hi; contradiction) | rfl

private theorem exec_shift_mask (s : State) (mem : Memory) (x : BitVec 32)
    (admit : maskDomain x) (hi : x.slt 54#32 = false)
    (value : low32 s .rax = 2#32) (count : (s.read .rcx).setWidth 8 = x.setWidth 8 + 0xca#8) :
    Ext9.exec shiftEax s mem 2 = .ok (shiftMaskState s (maskEval x)) mem := by
  have shifted : Ext.ShiftOp.result .shl (low32 s .rax) ((Ext.Count.cl.raw s).toNat % 32) =
      (maskEval x).setWidth 32 := by
    change Ext.ShiftOp.result .shl (low32 s .rax) (((s.read .rcx).setWidth 8).toNat % 32) = _
    rw [value, count]
    exact mask_shift_result x admit hi
  simp only [shiftEax, exec_shift, shift32, shiftMaskState, shifted]

private theorem gccCount (s : State) :
    ((mov32 (mov32 s .rcx (low32 s .rdi + 0xffffffca#32) 3) .rax 2#32 5).read .rcx).setWidth 8 =
      (low32 s .rdi).setWidth 8 + 0xca#8 := by
  let v := low32 s .rdi + 0xffffffca#32
  let t := mov32 s .rcx v 3
  calc
    _ = (t.read .rcx).setWidth 8 :=
      congrArg (BitVec.setWidth 8) (Ext.Sz.read_write_other .d (tick t 5) .rax .rcx 2#32 (by decide))
    _ = (v.setWidth 64).setWidth 8 :=
      congrArg (BitVec.setWidth 8) (Ext.write_d_read (tick s 3) .rcx v)
    _ = v.setWidth 8 := BitVec.setWidth_setWidth_of_le _ (by decide)
    _ = _ := BitVec.setWidth_add (low32 s .rdi) 0xffffffca#32 (by decide)

private theorem clangCount (s : State) :
    ((mov32 (mov32 (addDilState s) .rax 2#32 5) .rcx
        (low32 (addDilState s) .rdi) 2).read .rcx).setWidth 8 =
      (low32 s .rdi).setWidth 8 + 0xca#8 := by
  let rdi := (addDilState s).read .rdi
  change (((rdi.setWidth 32).setWidth 64).setWidth 8) = _
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64),
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]
  change ((Ext.writeByte (tick s 4) .rdi ((s.read .rdi).setWidth 8 + 0xca#8)).read .rdi).setWidth 8 =
    _
  rw [Ext.writeByte_read_low]
  simp [low32]

local macro "mask_frame" : tactic =>
  `(tactic| (refine ⟨rfl, ?_⟩ <;> (intro reg saved) <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at saved) <;>
    simp only [State.read, State.write, Silmaril.Machine.RegisterFile.write, mov32, flags32,
      binary32, addDilState, shift32, shiftMaskState, tick, Ext.Sz.write, Ext.writeByte,
      ite_eq_right saved.1, ite_eq_right saved.2.1, ite_eq_right saved.2.2]))

theorem maskGcc_validates : MaskCorrect maskGccObject [.rax, .rcx, .rdx] maskEval 10 := by
  intro bias m exit mapped call domain
  have pc := mapped.rip
  have image := loaded mapped
  let x := low32 m.core .rdi
  cases lo : x.sle 53#32
  · refine ⟨5, ?_, by decide, ?_, ?_, ?trace⟩
    case trace =>
      advance maskGcc_syntax maskGccCode 0 4 image pc using exec_cmp _ _ _ _
      advance_with maskGcc_syntax maskGccCode 1 3 image pc by
        refine exec_branch _ _ _ _ false ?_
        change Ext.Cond.le.eval (Ext.subFlagsN x 53#32) = some false
        simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, lo]
      advance maskGcc_syntax maskGccCode 2 2 image pc using exec_lea32 _ _ _ _
      advance maskGcc_syntax maskGccCode 3 1 image pc using exec_movImm _ _ _ _
      advance_with maskGcc_syntax maskGccCode 4 0 image pc by
        refine exec_shift_mask _ _ x domain ((mask_split x).trans lo) rfl ?_
        exact gccCount _
      return_at maskGcc_syntax maskGccCode 5 m image pc call
    · mask_frame
    · exact shiftMask_read _ _
  · cases inOp : x == 50#32
    · refine ⟨9, ?_, by decide, ?_, ?_, ?trace⟩
      case trace =>
        advance maskGcc_syntax maskGccCode 0 8 image pc using exec_cmp _ _ _ _
        advance_with maskGcc_syntax maskGccCode 1 7 image pc by
          refine exec_branch _ _ _ _ true ?_
          change Ext.Cond.le.eval (Ext.subFlagsN x 53#32) = some true
          simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, lo]
        advance maskGcc_syntax maskGccCode 6 6 image pc using exec_one _ _
        advance maskGcc_syntax maskGccCode 7 5 image pc using exec_cmp _ _ _ _
        advance_with maskGcc_syntax maskGccCode 8 4 image pc by
          refine exec_branch _ _ _ _ false ?_
          change Ext.Cond.e.eval (Ext.subFlagsN x 50#32) = some false
          rw [Ext.eval_subFlagsN]
          exact congrArg some inOp
        advance maskGcc_syntax maskGccCode 9 3 image pc using exec_cmp _ _ _ _
        advance maskGcc_syntax maskGccCode 10 2 image pc using exec_movImm _ _ _ _
        advance maskGcc_syntax maskGccCode 11 1 image pc using exec_movImm _ _ _ _
        advance_with maskGcc_syntax maskGccCode 12 0 image pc by
          refine exec_cmov _ _ _ _ (x == 51#32) ?_
          change Ext.Cond.e.eval (Ext.subFlagsN x 51#32) = some (x == 51#32)
          exact Ext.eval_subFlagsN _ _ .e
        return_at maskGcc_syntax maskGccCode 13 m image pc call
      · mask_frame
      · change ((if x == 51#32 then 256#32 else 128#32).setWidth 64).setWidth 16 = maskEval x
        cases nullOp : x == 51#32 <;> simp [maskEval, mask_split, lo, inOp, nullOp]
    · refine ⟨5, ?_, by decide, ?_, ?_, ?trace⟩
      case trace =>
        advance maskGcc_syntax maskGccCode 0 4 image pc using exec_cmp _ _ _ _
        advance_with maskGcc_syntax maskGccCode 1 3 image pc by
          refine exec_branch _ _ _ _ true ?_
          change Ext.Cond.le.eval (Ext.subFlagsN x 53#32) = some true
          simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, lo]
        advance maskGcc_syntax maskGccCode 6 2 image pc using exec_one _ _
        advance maskGcc_syntax maskGccCode 7 1 image pc using exec_cmp _ _ _ _
        advance_with maskGcc_syntax maskGccCode 8 0 image pc by
          refine exec_branch _ _ _ _ true ?_
          change Ext.Cond.e.eval (Ext.subFlagsN x 50#32) = some true
          rw [Ext.eval_subFlagsN]
          exact congrArg some inOp
        return_at maskGcc_syntax maskGccCode 13 m image pc call
      · mask_frame
      · change 1#16 = maskEval x
        simp [maskEval, mask_split, lo, inOp]

theorem maskClang_validates : MaskCorrect maskClangObject [.rax, .rcx, .rdi] maskEval 11 := by
  intro bias m exit mapped call domain
  have pc := mapped.rip
  have image := loaded mapped
  let x := low32 m.core .rdi
  cases lo : x.slt 54#32
  · refine ⟨6, ?_, by decide, ?_, ?_, ?trace⟩
    case trace =>
      advance maskClang_syntax maskClangCode 0 5 image pc using exec_cmp _ _ _ _
      advance_with maskClang_syntax maskClangCode 1 4 image pc by
        refine exec_branch _ _ _ _ false ?_
        change Ext.Cond.l.eval (Ext.subFlagsN x 54#32) = some false
        simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, lo]
      advance maskClang_syntax maskClangCode 2 3 image pc using exec_addDil _ _
      advance maskClang_syntax maskClangCode 3 2 image pc using exec_movImm _ _ _ _
      advance maskClang_syntax maskClangCode 4 1 image pc using exec_mov _ _ _ _
      advance_with maskClang_syntax maskClangCode 5 0 image pc by
        refine exec_shift_mask _ _ x domain lo rfl ?_
        exact clangCount _
      return_at maskClang_syntax maskClangCode 6 m image pc call
    · mask_frame
    · exact shiftMask_read _ _
  · refine ⟨10, ?_, by decide, ?_, ?_, ?trace⟩
    case trace =>
      advance maskClang_syntax maskClangCode 0 9 image pc using exec_cmp _ _ _ _
      advance_with maskClang_syntax maskClangCode 1 8 image pc by
        refine exec_branch _ _ _ _ true ?_
        change Ext.Cond.l.eval (Ext.subFlagsN x 54#32) = some true
        simp [Ext.eval_subFlagsN, Ext.Cond.afterCmp, lo]
      advance maskClang_syntax maskClangCode 7 7 image pc using exec_xorEcx _ _
      advance maskClang_syntax maskClangCode 8 6 image pc using exec_cmp _ _ _ _
      advance_with maskClang_syntax maskClangCode 9 5 image pc by
        refine exec_set _ _ _ _ (x == 51#32) ?_
        change Ext.Cond.e.eval (Ext.subFlagsN x 51#32) = some (x == 51#32)
        exact Ext.eval_subFlagsN _ _ .e
      advance maskClang_syntax maskClangCode 10 4 image pc using exec_shift _ _ _ _ _
      advance maskClang_syntax maskClangCode 11 3 image pc using exec_subEcx _ _
      advance maskClang_syntax maskClangCode 12 2 image pc using exec_cmp _ _ _ _
      advance maskClang_syntax maskClangCode 13 1 image pc using exec_one _ _
      advance_with maskClang_syntax maskClangCode 14 0 image pc by
        refine exec_cmov _ _ _ _ (x != 50#32) ?_
        change Ext.Cond.ne.eval (Ext.subFlagsN x 50#32) = some (x != 50#32)
        exact Ext.eval_subFlagsN _ _ .ne
      return_at maskClang_syntax maskClangCode 15 m image pc call
    · mask_frame
    · by_cases inOp : x = 50#32 <;> by_cases nullOp : x = 51#32 <;>
        have inOp' := inOp <;> have nullOp' := nullOp <;>
        simp only [x, low32, State.read] at lo inOp' nullOp' <;>
        simp [maskEval, lo, inOp, nullOp, inOp', nullOp', State.read, State.write,
          Silmaril.Machine.RegisterFile.write, mov32, flags32, binary32, shift32, tick,
          Ext.Sz.write, Ext.writeByte, low32, Ext.ShiftOp.result, Ext.Count.raw, Ext.AluOp.resultN,
          byte]

private theorem clz_validates {f : PureLeaf.FunctionObject} (ok : check f clzCode = true) :
    ClzCorrect f clzEval := by
  intro bias m exit mapped call nonzero
  let scanned := { Ext.Sz.q.write (tick m.core 4) .rax
    (BitVec.ofNat 64 (Ext9.bsrIndex (m.core.read .rdi))) with flags := Ext9.scanFlags }
  let result := binary32 scanned .xor .rax 63#32 3
  have scan : Ext9.exec bsrRdi m.core m.memory 4 = .ok scanned m.memory := by
    simp [Ext9.exec, Ext9.execNew, Ext.readRM, Ext.Sz.read, Ext.Sz.bits, nonzero,
      scanned, tick, Ext.retire, Ext.Sz.write, State.write]
  have image := loaded mapped
  refine ⟨result, ⟨rfl, ?_⟩, ?_, ?_⟩
  · intro r other
    simp [result, scanned, binary32, mov32, tick, Ext.Sz.write, State.read, State.write,
      Silmaril.Machine.RegisterFile.write, other]
  · simp [result, scanned, binary32, mov32, tick, low32, clzEval, Ext.Sz.write,
      Ext.AluOp.resultN, State.read, State.write, Silmaril.Machine.RegisterFile.write]
  · refine Silmaril.X86.PureLeaf.Listing.next (e := clzCode[0]) ok (List.getElem_mem (by decide))
      image (by simpa [clzCode, base] using mapped.rip) (by exact id) rfl scan ?_
    refine Silmaril.X86.PureLeaf.Listing.next (e := clzCode[1]) ok (List.getElem_mem (by decide))
      image (by simpa [scanned, tick, clzCode, base] using congrArg (· + 4#64) mapped.rip)
      (by exact id) rfl (exec_xorClz scanned m.memory) ?_
    refine Silmaril.X86.PureLeaf.Listing.ret (e := clzCode[2]) ok (List.getElem_mem (by decide))
      rfl image ?_ call ?_
    · change (m.core.rip + 4#64) + 3#64 = base f bias + 7#64
      rw [mapped.rip, BitVec.add_assoc]
      rfl
    · simp [result, scanned, binary32, mov32, tick, Ext.Sz.write, State.read, State.write,
        Silmaril.Machine.RegisterFile.write]

theorem clzGcc_validates : ClzCorrect clzGccObject clzEval := clz_validates clzGcc_syntax

theorem clzClang_validates : ClzCorrect clzClangObject clzEval := clz_validates clzClang_syntax

end Silmaril.Proofs.Elf.Corpus.SqliteDiagnosticPredicates
