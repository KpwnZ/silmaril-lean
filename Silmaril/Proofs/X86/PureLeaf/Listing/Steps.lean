module

public import Silmaril.X86.PureLeaf.Listing.Defs
import Silmaril.X86.Open9.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.X86.PureLeaf.Listing

open Silmaril.X86 Silmaril.X86.PureLeaf.Listing
open Silmaril.X86.PureLeaf (FunctionObject EntryMapped CallReady finishRegisters)
open Silmaril.X86.PureLeaf.CFG (FirstReturn IsReturn nearRet)

theorem loaded {f : FunctionObject} {bias : Nat} {m : MState}
    (mapped : EntryMapped f bias m) : Ext.Loaded m.memory (base f bias) f.body := by
  have span := mapped.loaded 0 f.body.length (by simp [FunctionObject.atBias])
  have address : (base f bias).toNat = (f.atBias bias).base := by
    unfold base
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := mapped.fits; omega)]
  simpa [Ext.Loaded, address, FunctionObject.atBias] using span

private theorem facts {f : FunctionObject} {code : List Entry} {e : Entry}
    (ok : check f code = true) (member : e ∈ code) :
    0 < e.length ∧ e.offset + e.length ≤ f.body.length ∧
      Open9.decode (e.bytes f) = some (e.instruction, e.length) := by
  have each : code.all (·.check f) = true := (Bool.and_eq_true_iff.mp ok).2
  exact of_decide_eq_true (List.all_eq_true.mp each e member)

private theorem fetch {f : FunctionObject} {b : Word} {memory : Silmaril.Process.Memory}
    {e : Entry} {pc : Word}
    (image : Ext.Loaded memory b f.body) (atEntry : pc = b + BitVec.ofNat 64 e.offset)
    (pos : 0 < e.length) (fit : e.offset + e.length ≤ f.body.length) :
    memory.fetchBytes pc.toNat e.length = some (e.bytes f) := by
  rw [atEntry, Ext.Loaded.toNat_add image (offset := e.offset) (by omega)]
  exact image.fetchBytes_sub pos fit

theorem next {f : FunctionObject} {code : List Entry} {e : Entry}
    {b exit : Word} {initial final : MState} {slot n : Nat} {s t : State}
    (ok : check f code = true) (member : e ∈ code)
    (image : Ext.Loaded initial.memory b f.body)
    (pc : s.rip = b + BitVec.ofNat 64 e.offset)
    (nr : ¬ IsReturn e.instruction) (access : MemEvent.ext9Accesses e.instruction s e.length = [])
    (exec : Ext9.exec e.instruction s initial.memory e.length = .ok t initial.memory)
    (tail : FirstReturn exit slot n ⟨t, initial.memory⟩ final) :
    FirstReturn exit slot (n + 1) ⟨s, initial.memory⟩ final := by
  obtain ⟨pos, fit, dec⟩ := facts ok member
  exact .next (fetch image pc pos fit) dec nr access (Open9.step_of_listed image pc fit dec exec) tail

theorem ret {f : FunctionObject} {code : List Entry} {e : Entry}
    {b exit : Word} {initial : MState} {s : State}
    (ok : check f code = true) (member : e ∈ code) (result : e.instruction = nearRet)
    (image : Ext.Loaded initial.memory b f.body)
    (pc : s.rip = b + BitVec.ofNat 64 e.offset)
    (call : CallReady initial exit) (rsp : s.read .rsp = initial.core.read .rsp) :
    FirstReturn exit (initial.core.read .rsp).toNat 0 ⟨s, initial.memory⟩
      (finishRegisters initial exit s) := by
  obtain ⟨pos, fit, dec⟩ := facts ok member
  rw [result] at dec
  have slot : initial.memory.readBytes (s.read .rsp).toNat 8 =
      some (Silmaril.Machine.LittleEndian.encodeWords [exit]) := by
    rw [rsp]
    exact call.returnSlot
  have popped : popWord s initial.memory = some
      (exit, s.write .rsp (s.read .rsp + 8#64)) := by
    simp [popWord, slot]
  refine .ret (fetch image pc pos fit) dec (by rw [← rsp]; rfl)
    (Open9.step_of_listed image pc fit dec ?_) rfl
  simp only [nearRet, Ext9.exec, Ext8.exec, Ext.exec, popped]
  rw [rsp]

end Silmaril.Proofs.X86.PureLeaf.Listing
