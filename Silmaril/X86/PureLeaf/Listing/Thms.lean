module

public import Silmaril.X86.PureLeaf.Listing.Defs
import Silmaril.Proofs.X86.PureLeaf.Listing.Steps

public section

namespace Silmaril.X86.PureLeaf.Listing

open Silmaril.X86.PureLeaf.CFG (IsReturn nearRet)

theorem loaded {f : FunctionObject} {bias : Nat} {m : MState}
    (mapped : EntryMapped f bias m) : Ext.Loaded m.memory (base f bias) f.body :=
  Proofs.X86.PureLeaf.Listing.loaded mapped

theorem next {f : FunctionObject} {code : List Entry} {e : Entry}
    {b exit : Word} {initial final : MState} {slot n : Nat} {s t : State}
    (ok : check f code = true) (member : e ∈ code)
    (image : Ext.Loaded initial.memory b f.body)
    (pc : s.rip = b + BitVec.ofNat 64 e.offset)
    (nr : ¬ IsReturn e.instruction) (access : MemEvent.ext9Accesses e.instruction s e.length = [])
    (exec : Ext9.exec e.instruction s initial.memory e.length = .ok t initial.memory)
    (tail : CFG.FirstReturn exit slot n ⟨t, initial.memory⟩ final) :
    CFG.FirstReturn exit slot (n + 1) ⟨s, initial.memory⟩ final :=
  Proofs.X86.PureLeaf.Listing.next ok member image pc nr access exec tail

theorem ret {f : FunctionObject} {code : List Entry} {e : Entry}
    {b exit : Word} {initial : MState} {s : State}
    (ok : check f code = true) (member : e ∈ code) (result : e.instruction = nearRet)
    (image : Ext.Loaded initial.memory b f.body)
    (pc : s.rip = b + BitVec.ofNat 64 e.offset)
    (call : CallReady initial exit) (rsp : s.read .rsp = initial.core.read .rsp) :
    CFG.FirstReturn exit (initial.core.read .rsp).toNat 0 ⟨s, initial.memory⟩
      (finishRegisters initial exit s) :=
  Proofs.X86.PureLeaf.Listing.ret ok member result image pc call rsp

end Silmaril.X86.PureLeaf.Listing
