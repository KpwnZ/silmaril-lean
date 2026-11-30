module

public import Silmaril.Elf.Corpus.SqliteLinkedFatalCall.Defs
import Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Thms
import Silmaril.X86.Open9.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteLinkedFatalCall

open Silmaril.Elf.Corpus.SqliteLinkedFatalCall
open Silmaril.Elf.Corpus.SqliteDiagnosticPredicates (fatalEval fatalGcc_validates fatalClang_validates)
open Silmaril.Elf.Corpus.SqliteDiagnosticB (Correct)
open Silmaril.Semantics.FunctionBag
open Silmaril.X86
open Silmaril.X86.PureLeaf (EntryMapped CallReady finishRegisters)
open Silmaril.X86.PureLeaf.CFG (Preserved)

theorem flattened (p : Profile) (slot : Nat) :
    let w := p.link slot
    w.flatten.imports = p.openCalls ∧ w.flatten.exports = [p.leafExport slot] ∧
      w.flatten.wires = [⟨p.caller, p.site.offset, p.target⟩] := by
  cases p <;> simp [LinkWitness.flatten, LinkWitness.remaining, LinkWitness.resolve,
    Profile.link, Profile.binding, Profile.shape, Profile.callImport, Profile.openCalls,
    Profile.leafIngress, Profile.leafExport, Profile.caller, Profile.target, Binding.wire,
    Profile.site, gccSite, clangSite]

private theorem returnPC (p : Profile) (bias : Nat) : p.pc bias + 5#64 = p.exit bias := by
  simp [Profile.pc, Profile.exit, Site.continuation, ← Nat.add_assoc, BitVec.ofNat_add]

private theorem targetPC (p : Profile) (bias : Nat) :
    p.exit bias + p.site.displacement.signExtend 64 =
      BitVec.ofNat 64 (p.leaf.functionObject.atBias bias).base := by
  have linked : BitVec.ofNat 64 p.site.continuation + p.site.displacement.signExtend 64 =
      BitVec.ofNat 64 p.leaf.extent.address := by cases p <;> decide
  change BitVec.ofNat 64 (bias + p.site.continuation) + _ =
    BitVec.ofNat 64 (bias + p.leaf.extent.address + 0)
  simp only [Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc, linked]

private theorem leafCorrect (p : Profile) :
    Correct p.leaf.functionObject (fun _ => True) fatalEval p.maxLeafRetirements := by
  cases p
  · exact fatalGcc_validates
  · exact fatalClang_validates

theorem linkedCut {p : Profile} {bias : Nat} {pre : MState} (ready : Ready p bias pre) :
    ∃ final, Returned p bias pre [store (stackSlot pre), load (stackSlot pre)]
      (fatalEval (input pre)) final := by
  obtain ⟨_, _, _, _, _, _, _, _, _, width, _, decode, _⟩ := p.bound
  have hreturn : pre.core.rip + 5#64 = p.exit bias :=
    (congrArg (· + 5#64) ready.atCall).trans (returnPC p bias)
  obtain ⟨core, memory, pushed⟩ : ∃ core memory,
      pushWord pre.core pre.memory (p.exit bias) = some (core, memory) :=
    ⟨_, _, pushWord_eq_some ready.writable⟩
  let region := p.leaf.functionObject.atBias bias
  let middle : MState := ⟨{ core with rip := BitVec.ofNat 64 region.base }, memory⟩
  have executed : Ext9.exec p.site.instruction pre.core pre.memory 5 = .ok middle.core memory := by
    change (match pushWord pre.core pre.memory (pre.core.rip + 5#64) with
      | none => Ext.Result.dataFault
      | some (t, m) =>
        Ext.Result.ok { t with rip := pre.core.rip + 5#64 + p.site.displacement.signExtend 64 } m) = _
    rw [hreturn, pushed, targetPC]
  have step : Open9.step pre = some middle := by
    apply Open9.step_of_listed (o := 0) (l := 5) ready.windowMapped
    · simpa using ready.atCall
    · simp [Site.window, width]
    · simpa [Site.window, ← width] using decode
    · exact executed

  have frame := pushWord_writesOnly pushed
  have newRSP : middle.core.read .rsp = pre.core.read .rsp - 8#64 := by
    simp [middle, pushWord_state pushed, State.read_write_same]
  have slotEq : (middle.core.read .rsp).toNat = stackSlot pre := congrArg BitVec.toNat newRSP
  have stored : memory.readBytes (stackSlot pre) 8 =
      some (Silmaril.Machine.LittleEndian.encodeWords [p.exit bias]) :=
    pushWord_readBytes pushed ready.readable
  have mapped : EntryMapped p.leaf.functionObject bias middle := by
    refine ⟨ready.leafFits, rfl, ?_⟩
    intro offset length inside
    change offset + length ≤ region.bytes.length at inside
    change memory.readWith .execute (region.base + offset) length = _
    rw [Silmaril.X86.Memory.readWith_writesOnly frame .execute]
    · exact ready.leafMapped offset length inside
    · have separate : stackSlot pre + 8 ≤ region.base ∨
          region.base + region.bytes.length ≤ stackSlot pre := ready.separateLeaf
      change region.base + offset + length ≤ stackSlot pre ∨ stackSlot pre + 8 ≤ region.base + offset
      omega
  have windowFits := ready.windowFits
  have contFits : bias + p.site.continuation < 2 ^ 47 := by
    simp only [Site.continuation, Site.window, List.length_append, width] at windowFits ⊢
    omega
  have exitNat : (p.exit bias).toNat = bias + p.site.continuation := by
    simp only [Profile.exit, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have pcNat : (p.pc bias).toNat = bias + p.site.address := by
    simp only [Profile.pc, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have callReady : CallReady middle (p.exit bias) := by
    exact ⟨slotEq ▸ ready.aligned, slotEq ▸ ready.stackFits, exitNat ▸ contFits, slotEq ▸ stored⟩
  obtain ⟨steps, registers, bounded, preserved, value, returned⟩ :=
    leafCorrect p mapped callReady trivial
  rw [slotEq] at returned
  let final := finishRegisters middle (p.exit bias) registers
  have arg : input middle = input pre := by
    simp [input, middle, pushWord_state pushed, State.read_write_other]
  have rsp : final.core.read .rsp = pre.core.read .rsp := by
    simp [final, finishRegisters, newRSP, State.read_write_same]
  have finalRegisters : Preserved pre.core final.core := by
    refine ⟨?_, ?_⟩
    · simpa [final, finishRegisters, middle, pushWord_state pushed] using preserved.1
    · intro r a c d
      by_cases rStack : r = .rsp
      · simpa [rStack] using rsp
      · simpa [final, finishRegisters, middle, pushWord_state pushed,
          State.read_write_other, rStack] using preserved.2 r a c d
  have contMapped : final.memory.fetchBytes (p.exit bias).toNat p.site.continuationBytes.length =
      some p.site.continuationBytes := by
    have contWidth : p.site.continuationBytes.length = 2 := by cases p <;> decide
    have fetch := ready.windowMapped.fetchBytes_sub (offset := 5) (len := 2) (by decide)
      (by simp [Site.window, width, contWidth])
    rw [pcNat, show bias + p.site.address + 5 = bias + p.site.continuation by
      simp [Site.continuation, Nat.add_assoc]] at fetch
    rw [exitNat, contWidth]
    change memory.readWith .execute (bias + p.site.continuation) 2 = _
    rw [Silmaril.X86.Memory.readWith_writesOnly frame .execute]
    · simpa only [Site.window, List.drop_left' width,
        List.take_of_length_le contWidth.le, Silmaril.Process.Memory.fetchBytes] using fetch
    · have separate := ready.separateWindow
      change bias + p.site.continuation + 2 ≤ stackSlot pre ∨
        stackSlot pre + 8 ≤ bias + p.site.continuation
      simp only [Site.window, List.length_append, Site.continuation, width, contWidth] at separate ⊢
      omega

  let slot := stackSlot pre
  let w := p.link slot
  have callAllowed : w.flatten.Allows p.caller (.internal p.site.offset p.target) := by
    change ⟨p.caller, p.site.offset, p.target⟩ ∈ w.flatten.wires
    rw [(flattened p slot).2.2]
    simp
  have leafAllowed : w.flatten.Allows p.target .returned := by
    change p.target ∈ [p.caller, p.target]
    simp
  have dispatch : w.dispatch (.openPort (p.callImport slot).cut.name) =
      .internal p.site.offset p.target := rfl
  refine ⟨final, ?_, rfl, rfl, contMapped, rsp, ?_, finalRegisters, frame, stored⟩
  · refine .internal (first := [store slot]) (rest := [load slot]) (middle := middle)
      (site := p.site.offset) (target := p.target) ?_ (.returned ?_)
    · exact ⟨⟨_, Or.inl ⟨rfl, ready, rfl, step, rfl, rfl⟩, dispatch⟩, callAllowed⟩
    · exact ⟨⟨_, Or.inr ⟨rfl, mapped, callReady, slotEq, rfl, rfl, steps, bounded, returned⟩,
        rfl⟩, leafAllowed⟩
  · rw [← arg]
    simpa [final, finishRegisters, State.read_write_other, input] using value

end Silmaril.Proofs.Elf.Corpus.SqliteLinkedFatalCall
