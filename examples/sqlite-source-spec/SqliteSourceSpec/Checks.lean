module

public import Silmaril.Compiler.C.PureSpec.Sqlite.Thms
public import Silmaril.Semantics.FunctionBag.Spec.Thms
public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Thms
public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Thms
public import Silmaril.Elf.Corpus.SqliteJulianDay.Thms

@[expose] public section

namespace SqliteSourceSpec

open Silmaril.Compiler.C.PureSpec Silmaril.Compiler.C.PureSpec.Sqlite
open Silmaril.Semantics.FunctionBag

structure Definition where
  signature : Signature
  code : Body signature.params signature.result

structure CallState where
  args : List Int
  result : Int

def threadsafeId : FunctionId := ⟨0, 0⟩
def julianId : FunctionId := ⟨0, 1⟩
def absId : FunctionId := ⟨0, 2⟩

def threadsafe : Export Signature Empty :=
  ⟨⟨sqlite3_threadsafeContract.symbol, threadsafeId, none⟩,
    sqlite3_threadsafeContract.symbol, sqlite3_threadsafeContract.signature, []⟩

def julian : Export Signature Empty :=
  ⟨⟨validJulianDayContract.symbol, julianId, none⟩,
    validJulianDayContract.symbol, validJulianDayContract.signature, []⟩

def abs : Export Signature Empty :=
  ⟨⟨sqlite3AbsInt32Contract.symbol, absId, none⟩,
    sqlite3AbsInt32Contract.symbol, sqlite3AbsInt32Contract.signature, []⟩

def shape : Shape Signature Empty := ⟨[threadsafeId, julianId, absId], [], [], [threadsafe, julian, abs], []⟩

def sourceBag : Bag shape Definition Empty where
  body f :=
    if f.val = threadsafeId then ⟨sqlite3_threadsafeContract.signature, sqlite3_threadsafeBody⟩
    else if f.val = julianId then ⟨validJulianDayContract.signature, validJulianDayBody⟩
    else ⟨sqlite3AbsInt32Contract.signature, sqlite3AbsInt32Body⟩
  residual := []

def sourceStep (body : Definition) (before : CallState) (trace : List Empty)
    (move : Transfer) (after : CallState) : Prop :=
  body.code.denotes before.args before.args after.result after.args ∧ trace = [] ∧ move = .returned

def sourceObservation (spec : Contract) (before : CallState) (trace : List Empty)
    (after : CallState) : Prop :=
  spec.denotes before.args before.args after.result after.args ∧ trace = []

def contractFor (port : Export Signature Empty) : Contract :=
  if port = threadsafe then sqlite3_threadsafeContract
  else if port = julian then validJulianDayContract
  else sqlite3AbsInt32Contract

def publish (name : String) : Bool := name != "sqlite3AbsInt32"

def sourceAPI : Spec.View Signature Empty Contract := Spec.view shape publish contractFor

theorem valid_shape : shape.Valid := by decide

theorem public_names : sourceAPI.exports.map (·.name) = ["sqlite3_threadsafe", "validJulianDay"] := rfl

theorem source_obligations : sourceAPI.obligations = [] := rfl

private theorem source_run_iff (f : {f // f ∈ shape.members})
    (before : CallState) (trace : List Empty) (after : CallState) :
    Run (Step.Within shape (sourceBag.step sourceStep)) f.val before trace none after ↔
      (sourceBag.body f).code.denotes before.args before.args after.result after.args ∧ trace = [] := by
  constructor
  · intro h
    cases h with
    | returned localStep =>
      obtain ⟨⟨_, denotes, effects, _⟩, _⟩ := localStep
      exact ⟨denotes, effects⟩
    | internal localStep _ =>
      obtain ⟨⟨_, _, _, move⟩, _⟩ := localStep
      cases move
  · rintro ⟨denotes, effects⟩
    exact .returned ⟨⟨f.property, denotes, effects, rfl⟩, f.property⟩

theorem source_agrees : Spec.Agrees shape publish (sourceBag.step sourceStep) contractFor sourceObservation := by
  intro port listed before trace after
  change port ∈ [threadsafe, julian] at listed
  rcases List.mem_cons.mp listed with rfl | listed
  · exact (source_run_iff ⟨threadsafeId, by decide⟩ before trace after).trans
      (and_congr_left' (threadsafe_checked.denotes_iff _ _ _ _))
  · obtain rfl := List.mem_singleton.mp listed
    exact (source_run_iff ⟨julianId, by decide⟩ before trace after).trans
      (and_congr_left' (julian_checked.denotes_iff _ _ _ _))

theorem named_returns (name : String) (before : CallState) (trace : List Empty) (after : CallState) :
    sourceAPI.returns sourceObservation name before trace after ↔
      ∃ port ∈ Spec.ambient shape publish, port.cut.name = name ∧
        Run (Step.Within shape (sourceBag.step sourceStep)) port.cut.target before trace none after :=
  Spec.returns_iff source_agrees name before trace after

namespace Retained

open Silmaril.Elf.Corpus.SqliteJulianDay (result candidate candidate_result)
open Silmaril.Elf.Corpus.SqliteJulianDay.Bag
open Silmaril.X86 (MState State Word)
open Silmaril.X86.MemEvent (Event)
open Silmaril.X86.PureLeaf (evalRegisterOps)
open Silmaril.Formats.Sqlite
open Silmaril.Compile.C.Sem

theorem result_agrees (word : Word) :
    result word = BitVec.ofInt 64 (validJulianDay word.toInt) := by
  unfold result validJulianDay DateTime.validIJD DateTime.maxIJD
  by_cases h : 0 ≤ word.toInt ∧ word.toInt ≤ 464269060799999 <;> simp [h]

theorem candidate_returns_generated (s : State) :
    (evalRegisterOps candidate s).read .rax = BitVec.ofInt 64 (validJulianDay (s.read .rdi).toInt) :=
  (candidate_result s).trans (result_agrees (s.read .rdi))

theorem result_denotes {Frame : Type} {arg value : Word} {before after : Frame}
    (ret : value = BitVec.ofInt 64 (validJulianDay arg.toInt)) (frame : after = before) :
    validJulianDayContract.denotes [arg.toInt] before value.toInt after := by
  have domain : validJulianDayContract.domain [arg.toInt] := by
    refine ⟨?_, trivial⟩
    exact decide_eq_true ⟨BitVec.le_toInt arg, BitVec.toInt_lt⟩
  refine ⟨domain, ?_, frame⟩
  change value.toInt = validJulianDay arg.toInt
  rw [ret]
  unfold validJulianDay
  split <;> rfl

theorem assembly_returns_generated {raw : Silmaril.Formats.ELF.Bytes} {base slot : Nat}
    {exit : Word} {before : MState} (bound : LeafBound raw) (entry : Admitted base slot exit leaf before) :
    ∃ after,
      Run ((assembly slot).step (MachineStep base slot exit)) leaf before [⟨.load, slot, 8, false⟩] none after ∧
      Run (Step.Within (leafShape slot) ((registerIR slot).step (IRStep exit)))
        leaf before [⟨.load, slot, 8, false⟩] none after ∧
      after.core.read .rax = BitVec.ofInt 64 (validJulianDay (before.core.read .rdi).toInt) ∧
      validJulianDayContract.denotes [(before.core.read .rdi).toInt]
        before.memory (after.core.read .rax).toInt after.memory := by
  obtain ⟨after, machine, ir, ret, frame⟩ := oneMember bound entry
  have specRet := ret.trans (result_agrees _)
  exact ⟨after, machine, ir, specRet, result_denotes specRet frame⟩

/-- The published leaf retains the ABI return-slot effect. The caller slice and
its resolved ingress are represented only in the underlying link witness. -/
def linkedAPI (slot : Nat) (tailEffects : List Event) : Spec.View ABI Event Contract :=
  Spec.view (Call.link slot tailEffects).flatten (fun _ => true) (fun _ => validJulianDayContract)

theorem linked_names (slot : Nat) (tailEffects : List Event) :
    (linkedAPI slot tailEffects).exports.map (·.name) = ["validJulianDay"] ∧
    (linkedAPI slot tailEffects).obligations = [Spec.obligation (Call.errorTail tailEffects)] := by
  have flat := Call.flattened slot tailEffects
  unfold linkedAPI Spec.view Spec.ambient Shape.restrictAPI
  rw [flat.1, flat.2.1]
  exact ⟨rfl, rfl⟩

theorem linked_edge_returns_generated {raw : Silmaril.Formats.ELF.Bytes} {before : MState}
    (bound : Call.Bound raw) (ready : Call.Ready raw before) (tailEffects : List Event) :
    let slot := Call.stackSlot before
    let witness := Call.link slot tailEffects
    let trace := [Call.store slot, Call.load slot]
    ∃ after,
      Run (Step.Within witness.flatten (witness.wiredStep (Call.assemblyStep raw slot)))
        Call.caller before trace none after ∧
      Run (Step.Within witness.flatten (witness.wiredStep (Call.irStep raw slot)))
        Call.caller before trace none after ∧
      after.core.rip = Call.continuation ∧ after.core.read .rsp = before.core.read .rsp ∧
      after.core.read .rax = BitVec.ofInt 64 (validJulianDay (before.core.read .rdi).toInt) ∧
      Silmaril.Process.Memory.WritesOnly before.memory after.memory slot 8 := by
  obtain ⟨after, machine, ir, rip, rsp, ret, frame⟩ := Call.linkedCut bound ready tailEffects
  exact ⟨after, machine, ir, rip, rsp, ret.trans (result_agrees _), frame⟩

end Retained

end SqliteSourceSpec
