module

public import Silmaril.Elf.Corpus.SqliteLinkedFatalCall.Evidence
public import Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Defs
public import Silmaril.Semantics.FunctionBag.Defs

/-! A one-call cut of the retained backupUpdate in each diagnostic ET_DYN image. -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteLinkedFatalCall

open Silmaril.Elf.LeafBundle (Artifact Slice)
open Silmaril.Elf.Corpus.SqliteDiagnosticPredicates
open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.Process (Memory)
open Silmaril.Semantics.FunctionBag
open Silmaril.X86
open Silmaril.X86.PureLeaf (EntryMapped CallReady)
open Silmaril.X86.PureLeaf.CFG (FirstReturn Preserved)
open Silmaril.X86.MemEvent (Event ext9Accesses)

inductive Profile where
  | gcc | clang
  deriving DecidableEq, Repr

def Profile.artifact : Profile → Artifact
  | .gcc => gccArtifact
  | .clang => clangArtifact

def Profile.leaf : Profile → Slice
  | .gcc => fatalGccSlice
  | .clang => fatalClangSlice

def Profile.site : Profile → Site
  | .gcc => gccSite
  | .clang => clangSite

def Profile.maxLeafRetirements : Profile → Nat
  | .gcc => 8
  | .clang => 9

def Site.address (s : Site) : Nat := s.caller.address + s.offset
def Site.continuation (s : Site) : Nat := s.address + 5
def Site.window (s : Site) : List Byte := s.callBytes ++ s.continuationBytes

def Site.instruction (s : Site) : Silmaril.X86.Ext9.Instr :=
  .ext8 (.base (.call s.displacement))

/-- The host replay binds the site to an executable file extent. Check the
receipt identity, its bounds, the CALL decode and the signed ELF address sum. -/
def Profile.Bound (p : Profile) (artifact : Artifact) (leaf : Slice) (s : Site) : Prop :=
  artifact = p.artifact ∧ artifact.kind = .shared ∧ s.caller = p.site.caller ∧
    s.offset = p.site.offset ∧ s.caller.sha256 = artifact.sha256 ∧
    leaf = p.leaf ∧ leaf.check artifact = true ∧ leaf.hasRelocation = false ∧
    s.offset + s.window.length ≤ s.caller.size ∧ s.callBytes.length = 5 ∧
    s.continuationBytes = [0x85, 0xc0] ∧ Open9.decode s.callBytes = some (s.instruction, 5) ∧
    (s.continuation : Int) + s.displacement.toInt = leaf.extent.address ∧
    -(2 ^ 31 : Int) ≤ (leaf.extent.address : Int) - s.continuation ∧
    (leaf.extent.address : Int) - s.continuation < 2 ^ 31

instance (p : Profile) (a : Artifact) (l : Slice) (s : Site) : Decidable (p.Bound a l s) := by
  unfold Profile.Bound
  infer_instance

theorem Profile.bound (p : Profile) : p.Bound p.artifact p.leaf p.site := by
  cases p <;> decide

def Profile.pc (p : Profile) (bias : Nat) : Word := BitVec.ofNat 64 (bias + p.site.address)
def Profile.exit (p : Profile) (bias : Nat) : Word := BitVec.ofNat 64 (bias + p.site.continuation)

def Profile.caller (p : Profile) : FunctionId := ⟨0, p.site.caller.symbolIndex⟩
def Profile.target (p : Profile) : FunctionId := ⟨1, p.leaf.extent.symbolIndex⟩

/-- SysV AMD64 interfaces at the recorded sites. The page-copy arguments
are the backup pointer, page number, data pointer and integer update flag. -/
inductive ABI where
  | i32ToI32 | ptrToVoid | backupOnePage
  deriving DecidableEq, Repr

inductive Effect where
  | access (event : Event)
  | unmodeled
  deriving DecidableEq, Repr

def store (slot : Nat) : Effect := .access ⟨.store, slot, 8, false⟩
def load (slot : Nat) : Effect := .access ⟨.load, slot, 8, false⟩

def Profile.callImport (p : Profile) (slot : Nat) : Import ABI Effect :=
  ⟨⟨"backupUpdate:isFatalError", (p.caller, p.site.offset), some p.target⟩,
    "isFatalError", .i32ToI32, [load slot]⟩

def Profile.leafExport (p : Profile) (slot : Nat) : Export ABI Effect :=
  ⟨⟨"isFatalError", p.target, none⟩, "isFatalError", .i32ToI32, [load slot]⟩

def Profile.leafIngress (p : Profile) (slot : Nat) : Export ABI Effect :=
  { p.leafExport slot with
    cut := ⟨"isFatalError:from-backupUpdate", p.target, some (p.caller, p.site.offset)⟩ }

def Profile.openCalls (p : Profile) : List (Import ABI Effect) :=
  let unresolved (site : Nat) (name : String) (abi : ABI) : Import ABI Effect :=
    ⟨⟨"backupUpdate:" ++ name, (p.caller, site), none⟩, name, abi, [.unmodeled]⟩
  [unresolved p.site.mutexEnter "sqlite3_mutex_enter@plt" .ptrToVoid,
   unresolved p.site.backupOnePage "backupOnePage" .backupOnePage,
   unresolved p.site.mutexLeave "sqlite3_mutex_leave@plt" .ptrToVoid]

def Profile.shape (p : Profile) (slot : Nat) : Shape ABI Effect :=
  ⟨[p.caller, p.target], [], p.callImport slot :: p.openCalls,
    [p.leafExport slot, p.leafIngress slot], [store slot, load slot, .unmodeled]⟩

def Profile.binding (p : Profile) (slot : Nat) : Binding ABI Effect :=
  ⟨p.callImport slot, p.leafIngress slot⟩

def Profile.policy (p : Profile) (slot : Nat) : LinkPolicy ABI Effect Unit where
  permits b := b = p.binding slot
  placed _ _ := p.Bound p.artifact p.leaf p.site

def Profile.link (p : Profile) (slot : Nat) :
    LinkWitness (p.shape slot) (p.policy slot) where
  bindings := [p.binding slot]
  placement := ()
  checked := by
    simp [planValid, Binding.Compatible, Binding.wire, Profile.binding, Profile.shape,
      Profile.callImport, Profile.leafIngress, Profile.leafExport, Profile.caller, Profile.target]
  permits _ listed := List.mem_singleton.mp listed
  placed := p.bound

def stackSlot (pre : MState) : Nat := (pre.core.read .rsp - 8#64).toNat
def input (pre : MState) : BitVec 32 := (pre.core.read .rdi).setWidth 32

/-- The loaded windows share one bias. The scalar argument is already in EDI
and the current RSP admits the CALL's aligned, separate return slot. -/
structure Ready (p : Profile) (bias : Nat) (pre : MState) : Prop where
  atCall : pre.core.rip = p.pc bias
  windowFits : bias + p.site.address + p.site.window.length < 2 ^ 47
  windowMapped : Silmaril.X86.Ext.Loaded pre.memory (p.pc bias) p.site.window
  leafFits : (p.leaf.functionObject.atBias bias).base + p.leaf.functionObject.body.length < 2 ^ 47
  leafMapped : (p.leaf.functionObject.atBias bias).LoadedIn pre.memory
  aligned : stackSlot pre % 16 = 8
  stackFits : stackSlot pre + 8 < 2 ^ 47
  readable : pre.memory.Permitted .read (stackSlot pre) 8
  writable : pre.memory.Permitted .write (stackSlot pre) 8
  separateWindow : stackSlot pre + 8 ≤ bias + p.site.address ∨
    bias + p.site.address + p.site.window.length ≤ stackSlot pre
  separateLeaf : stackSlot pre + 8 ≤ (p.leaf.functionObject.atBias bias).base ∨
    (p.leaf.functionObject.atBias bias).base + p.leaf.functionObject.body.length ≤ stackSlot pre

/-- One native CALL retirement followed by the accepted leaf's first return.
These are the only steps of this cut. -/
def Profile.step (p : Profile) (bias slot : Nat) : Step MState Effect :=
  fun f pre trace move next =>
    (f = p.caller ∧ Ready p bias pre ∧ stackSlot pre = slot ∧
      Open9.step pre = some next ∧ trace = (ext9Accesses p.site.instruction pre.core 5).map .access ∧
      move = .openPort (p.callImport slot).cut.name) ∨
    (f = p.target ∧ EntryMapped p.leaf.functionObject bias pre ∧ CallReady pre (p.exit bias) ∧
      (pre.core.read .rsp).toNat = slot ∧ trace = [load slot] ∧ move = .returned ∧
      ∃ n, n + 1 ≤ p.maxLeafRetirements ∧ FirstReturn (p.exit bias) slot n pre next)

/-- The continuation is observed immediately after RET. The pushed return
word remains in memory and the remaining modeled bytes and permissions agree. -/
structure Returned (p : Profile) (bias : Nat) (pre : MState) (trace : List Effect)
    (value : BitVec 32) (final : MState) : Prop where
  run : let w := p.link (stackSlot pre)
    Run (Step.Within w.flatten (w.wiredStep (p.step bias (stackSlot pre))))
      p.caller pre trace none final
  effects : trace = [store (stackSlot pre), load (stackSlot pre)]
  rip : final.core.rip = p.exit bias
  continuationMapped : final.memory.fetchBytes (p.exit bias).toNat p.site.continuationBytes.length =
    some p.site.continuationBytes
  rsp : final.core.read .rsp = pre.core.read .rsp
  eax : (final.core.read .rax).setWidth 32 = value
  registers : Preserved pre.core final.core
  writes : Memory.WritesOnly pre.memory final.memory (stackSlot pre) 8
  returnWord : final.memory.readBytes (stackSlot pre) 8 = some (encodeWords [p.exit bias])

end Silmaril.Elf.Corpus.SqliteLinkedFatalCall
