module

public import Silmaril.Semantics.FunctionBag.Spec.Typed.Defs
public import DiagnosticPredicateResults
public import SqliteSourceSpec.Checks
public import Silmaril.X86.SqliteGetters.Guarded.Stock35401.Thms
public import Silmaril.Elf.Corpus.SqliteLinkedFatalCall.Thms

@[expose] public section

namespace SqliteNamedBag

open Silmaril.Semantics.FunctionBag
open Silmaril.Semantics.FunctionBag.Spec (TypedContract TypedView Implementation)
open Silmaril.Compiler.C.PureSpec (Body Contract Signature)
open Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates
open Silmaril.Elf.LeafBundle (Artifact Slice)
open Silmaril.Elf.Corpus.SqliteDiagnosticPredicates
open Silmaril.X86 (MState Word)
open Silmaril.X86.MemEvent (Event)
open Silmaril.X86.PureLeaf (EntryMapped CallReady finishRegisters)
open Silmaril.X86.PureLeaf.CFG (FirstReturn Preserved)
open Silmaril.X86.PureLeaf.Listing (Entry check)

inductive Root where
  | isFatalError | allowedOp
  deriving DecidableEq, Repr

def source : Root → Contract
  | .isFatalError => isFatalErrorContract
  | .allowedOp => allowedOpContract

def sourceBody : Root → Body [.i32] .i32
  | .isFatalError => isFatalErrorBody
  | .allowedOp => allowedOpBody

def predicate (root : Root) : TypedContract where
  Input := BitVec 32
  Output := BitVec 32
  domain input := (source root).domain [input.toInt]
  result input := BitVec.ofInt 32 ((source root).result [input.toInt])

theorem inDomain (root : Root) (input : BitVec 32) : (predicate root).domain input := by
  have h : Silmaril.Compiler.C.PureSpec.Scalar.i32.inRange input.toInt = true :=
    decide_eq_true ⟨BitVec.le_toInt input, BitVec.toInt_lt⟩
  cases root <;> exact ⟨h, trivial⟩

theorem sourceReturns (root : Root) (input : BitVec 32) :
    ((sourceBody root).run [input.toInt]).map (BitVec.ofInt 32) =
      .ok ((predicate root).result input) := by
  cases root
  · exact DiagnosticPredicateResults.fatalSource input
  · exact DiagnosticPredicateResults.allowedSource input

/-- A memory-effect summary indexed by origin and width. -/
inductive Effect where
  | returnSlotRead (bytes : Nat)
  deriving DecidableEq, Repr

def Root.id : Root → FunctionId
  | .isFatalError => ⟨0, 0⟩
  | .allowedOp => ⟨0, 1⟩

def port (root : Root) : Export Signature Effect :=
  let c := source root
  ⟨⟨c.symbol, root.id, none⟩, c.symbol, c.signature, [.returnSlotRead 8]⟩

def roots : List Root := [.isFatalError, .allowedOp]

def shape : Shape Signature Effect :=
  ⟨roots.map Root.id, [], [], roots.map port, [.returnSlotRead 8]⟩

def api : TypedView shape (fun _ => true) Root := ⟨roots, port, rfl, predicate⟩

theorem shape_valid : shape.Valid := by decide

example : api.find? "isFatalError" = some .isFatalError := rfl
example : api.find? "allowedOp" = some .allowedOp := rfl
example : (api.contract .allowedOp).result 51#32 = 1#32 := rfl
example : api.find? "operatorMask" = none := rfl
example : api.obligations = [] := rfl

structure Receipt where
  slice : Slice
  code : List Entry
  maxRetirements : Nat

structure Binary where
  artifact : Artifact
  receipt : Root → Receipt

/-- Every member ID in this two-root inventory selects exactly one receipt. -/
def Binary.bag (binary : Binary) : Bag shape Receipt Empty where
  body member :=
    binary.receipt (if member.val = Root.isFatalError.id then .isFatalError else .allowedOp)
  residual := []

def Binary.row (binary : Binary) (root : Root) : Receipt :=
  binary.bag.body ⟨root.id, by cases root <;> decide⟩

def gcc : Binary := ⟨gccArtifact, fun
  | .isFatalError => ⟨fatalGccSlice, fatalGccCode, 8⟩
  | .allowedOp => ⟨allowedGccSlice, allowedGccCode, 14⟩⟩

def clang : Binary := ⟨clangArtifact, fun
  | .isFatalError => ⟨fatalClangSlice, fatalClangCode, 9⟩
  | .allowedOp => ⟨allowedClangSlice, allowedClangCode, 15⟩⟩

structure CallEntry where
  bias : Nat
  state : MState
  exit : Word

def CallEntry.input (entry : CallEntry) : BitVec 32 := (entry.state.core.read .rdi).setWidth 32

def CallEntry.slot (entry : CallEntry) : Nat := (entry.state.core.read .rsp).toNat

def CallEntry.reads (entry : CallEntry) : List Event := [⟨.load, entry.slot, 8, false⟩]

def Receipt.implementation (row : Receipt) (root : Root) : Implementation (api.contract root) where
  Entry := CallEntry
  Event := Event
  ready input entry := input = entry.input ∧
    EntryMapped row.slice.functionObject entry.bias entry.state ∧ CallReady entry.state entry.exit
  trace _ entry := entry.reads
  returns entry trace value := trace = entry.reads ∧
    ∃ steps registers, steps + 1 ≤ row.maxRetirements ∧ Preserved entry.state.core registers ∧
      (registers.read .rax).setWidth 32 = value ∧
      FirstReturn entry.exit entry.slot steps entry.state
        (finishRegisters entry.state entry.exit registers)

/-- Disjoint mapped and file extents, a syntax check for each selected row,
and a separate first-return execution proof for each entry of this binary. -/
def Binary.Verified (binary : Binary) : Prop :=
  let first := (binary.row .isFatalError).slice.extent
  let second := (binary.row .allowedOp).slice.extent
  first.address + first.size ≤ second.address ∧ first.fileOffset + first.size ≤ second.fileOffset ∧
  (∀ root ∈ api.roots, let row := binary.row root
    row.slice.check binary.artifact = true ∧ row.slice.hasRelocation = false ∧
      check row.slice.functionObject row.code = true) ∧
  api.Implements fun root => (binary.row root).implementation root

private theorem Receipt.implements {root : Root} {row : Receipt}
    (correct : Silmaril.Elf.Corpus.SqliteDiagnosticB.Correct row.slice.functionObject
      (fun _ => True) (predicate root).result row.maxRetirements) :
    (row.implementation root).Correct := by
  rintro _ entry _ ⟨rfl, mapped, ready⟩
  exact ⟨rfl, correct mapped ready trivial⟩

theorem gcc_verified : gcc.Verified := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro root _
    cases root <;> decide
  · intro root _
    cases root
    · exact Receipt.implements DiagnosticPredicateResults.fatalGcc
    · exact Receipt.implements DiagnosticPredicateResults.allowedGcc

theorem clang_verified : clang.Verified := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro root _
    cases root <;> decide
  · intro root _
    cases root
    · exact Receipt.implements DiagnosticPredicateResults.fatalClang
    · exact Receipt.implements DiagnosticPredicateResults.allowedClang

namespace Retained

open Silmaril.Compiler.C.PureSpec.Sqlite (validJulianDayContract)
open Silmaril.Elf.Corpus.SqliteJulianDay.Bag (ABI leafExport)
open Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call (link flattened errorTail)

def julianDay : TypedContract where
  Input := BitVec 64
  Output := BitVec 32
  domain input := validJulianDayContract.domain [input.toInt]
  result input := BitVec.ofInt 32 (validJulianDayContract.result [input.toInt])

/-- The actual flattened call cut, publishing its independent leaf entry.
The CALL-site entry and execution are in `linked_edge_returns_generated`. -/
def api (slot : Nat) (effects : List Event) :
    TypedView (link slot effects).flatten (fun _ => true) Unit where
  roots := [()]
  port _ := leafExport slot
  covers := by
    unfold Spec.ambient Shape.restrictAPI
    rw [(flattened slot effects).2.1]
    rfl
  contract _ := julianDay

theorem openImports (slot : Nat) (effects : List Event) :
    (api slot effects).obligations = [Spec.obligation (errorTail effects)] := by
  unfold TypedView.obligations
  rw [(flattened slot effects).1]
  rfl

example (slot : Nat) (effects : List Event) :
    (api slot effects).obligations.map (·.name) = ["computeYMD+0x12b:datetimeError"] := by
  rw [openImports]
  rfl

end Retained

namespace Linked

open Silmaril.Elf.Corpus.SqliteLinkedFatalCall

/-- The flattened backupUpdate cut publishes the same scalar leaf contract.
Its internal wire and three open calls are visible on the boundary. -/
def api (profile : Profile) (slot : Nat) :
    TypedView (profile.link slot).flatten (fun _ => true) Unit where
  roots := [()]
  port _ := profile.leafExport slot
  covers := by
    unfold Spec.ambient Shape.restrictAPI
    rw [(flattened profile slot).2.1]
    rfl
  contract _ := predicate .isFatalError

theorem internalEdge (profile : Profile) (slot : Nat) :
    (profile.link slot).flatten.wires =
      [⟨profile.caller, profile.site.offset, ((api profile slot).port ()).cut.target⟩] :=
  (flattened profile slot).2.2

theorem openImports (profile : Profile) (slot : Nat) :
    (api profile slot).obligations = profile.openCalls.map Spec.obligation := by
  unfold TypedView.obligations
  rw [(flattened profile slot).1]

example (profile : Profile) (slot : Nat) :
    (api profile slot).obligations.map (·.name) =
      ["backupUpdate:sqlite3_mutex_enter@plt", "backupUpdate:backupOnePage",
       "backupUpdate:sqlite3_mutex_leave@plt"] := by rw [openImports]; rfl

example (profile : Profile) (slot : Nat) :
    (api profile slot).find? "isFatalError" = some () := rfl

example : ¬ Profile.gcc.Bound gccArtifact fatalGccSlice
    { gccSite with
      callBytes := [0xe8, 0xb6, 0xbb, 0xfa, 0xff]
      displacement := 0xfffabbb6 } := by decide

example : ¬ Profile.gcc.Bound gccArtifact fatalClangSlice gccSite := by decide
example : ¬ Profile.gcc.Bound clangArtifact fatalGccSlice gccSite := by decide

/-- At the CALL, low EDI already holds the input. Execution reaches the exact
continuation with the generated C result in low EAX and the modeled stack trace. -/
theorem backupUpdate_returns_generated {profile : Profile} {bias : Nat} {pre : MState}
    (ready : Ready profile bias pre) :
    ∃ final, Returned profile bias pre [store (stackSlot pre), load (stackSlot pre)]
      (((api profile (stackSlot pre)).contract ()).result (input pre)) final ∧
      (isFatalErrorBody.run [(input pre).toInt]).map (BitVec.ofInt 32) =
        .ok ((final.core.read .rax).setWidth 32) := by
  obtain ⟨final, run⟩ := linkedCut ready
  rw [DiagnosticPredicateResults.fatalEval_sound] at run
  exact ⟨final, run, (sourceReturns .isFatalError (input pre)).trans (congrArg Except.ok run.eax.symm)⟩

end Linked

namespace Getter

open Silmaril.X86.SqliteGetters.Guarded.Stock35401

/-- The existing paired theorem uses the same handwritten result query and
snapshot, with independently mapped objects, callers and traces. -/
theorem readonly_pair : Query.stmtReadonly.Agree
    gcc_sqlite3_stmt_readonly_body clang_sqlite3_stmt_readonly_body := stmtReadonly_both

theorem readonly_read_sizes (gccState clangState : MState) (snapshot : BitVec 32)
    (gccNotNull : gccState.core.read .rdi ≠ 0#64) (clangNotNull : clangState.core.read .rdi ≠ 0#64) :
    (Query.stmtReadonly.trace .gcc gccState snapshot).map Event.size = [1, 8] ∧
    (Query.stmtReadonly.trace .clang clangState snapshot).map Event.size = [4, 8] := by
  simp [Query.trace, gccNotNull, clangNotNull,
    Silmaril.X86.SqliteGetters.Guarded.fieldRead, Silmaril.X86.SqliteGetters.returnRead]

end Getter

end SqliteNamedBag

#print axioms SqliteNamedBag.inDomain
#print axioms SqliteNamedBag.sourceReturns
#print axioms SqliteNamedBag.gcc_verified
#print axioms SqliteNamedBag.clang_verified
#print axioms SqliteNamedBag.Retained.openImports
#print axioms SqliteSourceSpec.Retained.linked_edge_returns_generated
#print axioms SqliteNamedBag.Linked.internalEdge
#print axioms SqliteNamedBag.Linked.openImports
#print axioms SqliteNamedBag.Linked.backupUpdate_returns_generated
#print axioms SqliteNamedBag.Getter.readonly_pair
#print axioms SqliteNamedBag.Getter.readonly_read_sizes
