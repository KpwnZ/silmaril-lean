module

public import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs
import Silmaril.Languages.Python.Core.Closure.Executor.Thms
import Silmaril.Languages.Python.Core.Closure.Try.Thms
import Silmaril.Languages.Python.Core.Closure.Thms
import Silmaril.Languages.Python.Core.Closure.Finite.Dispatch.Thms
import Silmaril.Languages.Python.Core.Closure.Finite.Thms
import Silmaril.Semantics.Operational.Projection.Thms

public section

namespace Silmaril.Proofs.Languages.Python.Core.Closure.Finite.Executor

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Finite
open Silmaril.Languages.Python.Core.Closure.Finite.Executor
open Silmaril.Languages.Python.Core.Closure.Executor
  (Continuation Event GlobalLookup MetadataFailure MetadataField Stack Operand PreparedArgument Preparation
    evalCallIn evalCallWith evalPreparedCall prepareArguments prepareCall invokePrepared withHeap readHeap)
open Silmaril.Languages.Python.Core.Closure.Executor renaming advanceIn → coreAdvance,
  fail → coreFail, failDispatch → coreFailDispatch, failMetadata → coreFailMetadata, resumeStore → coreResumeStore,
  enter → coreEnter, runPrefixIn → coreRunPrefix, stepIn_iff → coreStepIff,
  callStockObject → coreCallStockObject, invokeNative → coreInvokeNative,
  afterTry → coreAfterTry, tryOperations → coreTryOperations,
  State → CoreState, Body → CoreBody
open Semantics.Operational

private theorem fail_project (heap : HeapTable) (stack : Stack) (error : Failure) :
    (fail heap stack error).project = coreFail heap.project stack error := by
  cases error <;> rfl

private theorem failDispatch_project (heap : HeapTable) (stack : Stack)
    (error : Silmaril.Languages.Python.Core.Closure.Dispatch.Failure) :
    (failDispatch heap stack error).project = coreFailDispatch heap.project stack error := by
  cases error with
  | call failure => exact fail_project heap stack failure
  | missingCode key => rfl
  | layoutMismatch expected actual => rfl

private theorem failMetadata_project (field : MetadataField) (heap : HeapTable) (stack : Stack)
    (error : MetadataFailure) :
    (failMetadata field heap stack error).project = coreFailMetadata field heap.project stack error := by
  cases error with
  | read failure => exact fail_project heap stack failure
  | code failure => exact failDispatch_project heap stack failure
  | unprofiled ref => rfl
  | wrongCodeNamesProfile ref actual => rfl
  | nonFunction => rfl

private theorem resumeStore_project {layout : Layout} (source : Snapshot layout) (destination : Slot layout)
    (value : Value) (body : CoreBody layout) (stack : Stack) :
    (resumeStore source destination value body stack).project =
      coreResumeStore source.heap.project source.frame destination value body stack := by
  unfold resumeStore coreResumeStore
  rw [← source.write_project destination value]
  cases source.write destination value with
  | error failure => exact fail_project source.heap stack failure
  | ok updated => rfl

private theorem dictionary_heap_project (table : HeapTable) (display : List Core.Module.Dictionary.Entry) :
    let data := Value.dictionaryData (Core.Module.Dictionary.build display)
    ((table.reserve 1).bind ⟨table.next⟩ data (Nat.lt_succ_self table.next)).project =
      (table.project.materializeDictionary display).2 := by
  let data := Value.dictionaryData (Core.Module.Dictionary.build display)
  have projected := HeapTable.write_project (table.reserve 1) ⟨table.next⟩ data
  rw [HeapTable.reserve_project] at projected
  have same : (table.project.reserve 1).write ⟨table.next⟩ data =
      some (table.project.materializeDictionary display).2 := Heap.allocate_write table.project data
  rw [same] at projected
  simpa [HeapTable.write, HeapTable.reserve, Nat.lt_succ_self] using projected

private theorem stockObject_project (heap : HeapTable) (arity : Nat) :
    Try.mapReached HeapTable.project (preparation.callStockObject heap arity) =
      Preparation.ordinary.callStockObject heap.project arity := by
  cases arity with
  | succ _ => rfl
  | zero =>
    let value := Value.stockObject ⟨heap.next⟩
    have projected := HeapTable.write_project (heap.reserve 1) ⟨heap.next⟩ value
    rw [HeapTable.reserve_project] at projected
    have same : (heap.project.reserve 1).write ⟨heap.next⟩ value =
        some (heap.project.materializeStockObject).2 := Heap.allocate_write heap.project value
    rw [same] at projected
    have heaps : ((heap.reserve 1).bind ⟨heap.next⟩ value (Nat.lt_succ_self heap.next)).project =
        (heap.project.materializeStockObject).2 := by
      simpa [HeapTable.write, HeapTable.reserve, Nat.lt_succ_self] using projected
    change EStateM.Result.ok value _ = EStateM.Result.ok value (heap.project.materializeStockObject).2
    rw [heaps]

private theorem callStockObject_project (heap : HeapTable) (caller : Call.Saved Continuation)
    (stack : Stack) (arity : Nat) :
    (callStockObject heap caller stack arity).project = coreCallStockObject heap.project caller stack arity := by
  rw [callStockObject, coreCallStockObject, ← stockObject_project]
  cases preparation.callStockObject heap arity with
  | ok => rfl
  | error error reached => exact fail_project reached stack error

private theorem withHeap_project {α : Type} (heap : HeapTable) (result : Except Failure α) :
    Try.mapReached HeapTable.project (withHeap heap result) = withHeap heap.project result := by
  cases result <;> rfl

private theorem invokePrepared_project (heap : HeapTable) (callee : Value) (arguments : List Value) :
    Try.mapReached HeapTable.project (invokePrepared preparation heap callee arguments) =
      invokePrepared Preparation.ordinary heap.project callee arguments := by
  unfold invokePrepared
  cases h : callee.nativeCallable? with
  | none => cases callee <;> rfl
  | some native => cases native <;> first | exact stockObject_project heap _ | exact withHeap_project heap _

private theorem prepareArguments_project {α : Type}
    {finite : α → EStateM Failure HeapTable Value} {ordinary : α → EStateM Failure Heap Value}
    (agrees : ∀ input heap, Try.mapReached HeapTable.project (finite input heap) = ordinary input heap.project)
    (inputs : List α) (heap : HeapTable) :
    Try.mapReached HeapTable.project (prepareArguments finite inputs heap) =
      prepareArguments ordinary inputs heap.project := by
  induction inputs generalizing heap with
  | nil => rfl
  | cons input inputs ih =>
    simp only [prepareArguments, ← agrees]
    cases finite input heap with
    | error => rfl
    | ok value reached =>
      have rest := ih reached
      simp only [Try.mapReached]
      rw [← rest]
      cases prepareArguments finite inputs reached <;> rfl

private theorem prepareCall_project
    {finiteCallee : EStateM Failure HeapTable Value} {ordinaryCallee : EStateM Failure Heap Value}
    {finiteArgs : EStateM Failure HeapTable (List Value)} {ordinaryArgs : EStateM Failure Heap (List Value)}
    (callee : ∀ heap, Try.mapReached HeapTable.project (finiteCallee heap) = ordinaryCallee heap.project)
    (args : ∀ heap, Try.mapReached HeapTable.project (finiteArgs heap) = ordinaryArgs heap.project)
    (heap : HeapTable) :
    Try.mapReached HeapTable.project (prepareCall finiteCallee finiteArgs heap) =
      prepareCall ordinaryCallee ordinaryArgs heap.project := by
  simp only [prepareCall, ← callee]
  cases finiteCallee heap with
  | error => rfl
  | ok value reached =>
    have rest := args reached
    simp only [Try.mapReached]
    rw [← rest]
    cases finiteArgs reached <;> rfl

private theorem preparedArgument_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (input : PreparedArgument layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project (input.evalWith preparation globals frame heap) =
      input.evalWith Preparation.ordinary globals frame heap.project := by
  cases input with
  | name => exact withHeap_project heap _
  | text => rfl
  | nullaryCall callee =>
    change Try.mapReached HeapTable.project (match callee.evalIn globals heap.project frame with
      | .ok saved => invokePrepared preparation heap saved []
      | .error failure => .error failure heap) = _
    simp only [PreparedArgument.evalWith, Preparation.ordinary, id_eq]
    cases callee.evalIn globals heap.project frame with
    | ok saved => exact invokePrepared_project heap saved []
    | error => rfl

private theorem evalWith_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (operand : Operand layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project (operand.evalWith preparation globals frame heap) =
      operand.prepareIn globals heap.project frame := by
  induction operand generalizing heap with
  | preparedCall callee arguments =>
    simp only [Operand.prepareIn, Operand.evalWith, evalPreparedCall]
    let read := (callee.evalIn globals · frame)
    have readProject (before : HeapTable) :
        Try.mapReached HeapTable.project (readHeap preparation read before) =
          readHeap Preparation.ordinary read before.project :=
      withHeap_project before (read before.project)
    rw [← prepareCall_project readProject
      (prepareArguments_project (preparedArgument_project globals frame) arguments) heap]
    cases prepareCall (readHeap preparation read)
        (prepareArguments (PreparedArgument.evalWith preparation globals frame) arguments) heap with
    | error => rfl
    | ok inputs reached =>
      obtain ⟨saved, values⟩ := inputs
      exact invokePrepared_project reached saved values
  | binaryInt op left right ihLeft ihRight =>
    simp only [Operand.prepareIn, Operand.evalWith, bind, EStateM.bind] at ihLeft ihRight ⊢
    rw [← ihLeft]
    cases left.evalWith preparation globals frame heap with
    | error => rfl
    | ok lhs reached =>
      simp only [Try.mapReached]
      rw [← ihRight]
      cases right.evalWith preparation globals frame reached with
      | error => rfl
      | ok rhs after => exact withHeap_project after _
  | _ => first | rfl | exact withHeap_project heap _

private theorem evalCallWith_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (callee : Operand layout) (arguments : List (Operand layout)) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalCallWith preparation globals frame callee arguments heap) =
      evalCallIn globals heap.project frame callee arguments :=
  prepareCall_project (evalWith_project globals frame callee)
    (prepareArguments_project (evalWith_project globals frame) arguments) heap

private theorem try_eval_project {layout : Layout} (globals : GlobalLookup)
    (environment : Snapshot layout) (operand : Operand layout) :
    Try.mapReached Snapshot.project ((tryOperations globals).eval environment operand) =
      (coreTryOperations globals).eval environment.project operand := by
  simp only [tryOperations, coreTryOperations, Snapshot.project]
  rw [← evalWith_project]
  cases operand.evalWith preparation globals environment.frame environment.heap <;> rfl

private theorem invokeNative_project (heap : HeapTable) (caller : Call.Saved Continuation)
    (stack : Stack) (arguments : List Value) (native : NativeCallable) :
    (invokeNative heap caller stack arguments native).project =
      coreInvokeNative heap.project caller stack arguments native := by
  cases native with
  | stockObject => exact callStockObject_project heap caller stack arguments.length
  | stockType =>
    simp only [invokeNative, coreInvokeNative]
    cases NativeCallable.invokePure heap.project arguments .stockType with
    | ok value => rfl
    | error error => exact fail_project heap stack error
  | assertEqual =>
    simp only [invokeNative, coreInvokeNative]
    cases NativeCallable.invokePure heap.project arguments .assertEqual with
    | ok value => rfl
    | error error => exact fail_project heap stack error
  | assertTrue =>
    simp only [invokeNative, coreInvokeNative]
    cases NativeCallable.invokePure heap.project arguments .assertTrue with
    | ok value => rfl
    | error error => exact fail_project heap stack error
  | assertFalse =>
    simp only [invokeNative, coreInvokeNative]
    cases NativeCallable.invokePure heap.project arguments .assertFalse with
    | ok value => rfl
    | error error => exact fail_project heap stack error
  | stockHasattr =>
    simp only [invokeNative, coreInvokeNative]
    cases NativeCallable.invokePure heap.project arguments .stockHasattr with
    | ok value => rfl
    | error error => exact fail_project heap stack error

private theorem enter_project (active : Silmaril.Languages.Python.Core.Closure.Finite.Dispatch.Active CoreBody Continuation) :
    (enter active).project = coreEnter active.project := rfl

private theorem afterTry_project {layout : Layout} (outcome : Try.Outcome (Snapshot layout))
    (next : CoreBody layout) (stack : Stack) :
    (afterTry outcome next stack).project =
      coreAfterTry (outcome.map Snapshot.project) next stack := by
  obtain ⟨environment, result⟩ := outcome
  cases result with
  | ok result => cases result; rfl
  | error failure => exact fail_project environment.heap stack failure

theorem advanceIn_project (rows : CodeRows) (globals : GlobalLookup) (source : State) :
    (advanceIn rows globals source).map Transition.project = coreAdvance rows.project globals source.project := by
  cases source with
  | running environment body stack =>
    cases body with
    | ret operand =>
      simp only [advanceIn, coreAdvance, State.project, Option.map_some, ← evalWith_project]
      cases operand.evalWith preparation globals environment.frame environment.heap with
      | ok value reached => rfl
      | error failure reached => exact congrArg some (fail_project reached stack failure)
    | store destination operand next =>
      simp only [advanceIn, coreAdvance, State.project, Option.map_some, ← evalWith_project]
      cases operand.evalWith preparation globals environment.frame environment.heap with
      | ok value reached => exact congrArg some (resumeStore_project ⟨reached, environment.frame⟩ destination value next stack)
      | error failure reached => exact congrArg some (fail_project reached stack failure)
    | storeDictionary destination entries next =>
      simp only [advanceIn, coreAdvance, State.project, Option.map_some]
      rw [resumeStore_project, dictionary_heap_project]
      rfl
    | assert test next =>
      simp only [advanceIn, coreAdvance, State.project, Option.map_some, ← evalWith_project]
      cases test.evalWith preparation globals environment.frame environment.heap with
      | ok value reached => cases truth : value.truth reached.project <;>
          simp [Try.mapReached, truth, Transition.project, State.project]
      | error failure reached => exact congrArg some (fail_project reached stack failure)
    | assertFreevars test next =>
      simp only [advanceIn, coreAdvance, State.project, Option.map_some]
      cases test.evalIn rows.project globals environment.heap.project environment.frame with
      | ok passes => cases passes <;> rfl
      | error failure => exact congrArg some (failMetadata_project .freevars environment.heap stack failure)
    | assertCellvars test next =>
      simp only [advanceIn, coreAdvance, State.project, Option.map_some]
      cases test.evalIn rows.project globals environment.heap.project environment.frame with
      | ok passes => cases passes <;> rfl
      | error failure => exact congrArg some (failMetadata_project .cellvars environment.heap stack failure)
    | assertCodeNames test next =>
      simp only [advanceIn, coreAdvance, State.project, Option.map_some]
      cases test.evalIn rows.project globals environment.heap.project environment.frame with
      | ok passes => cases passes <;> rfl
      | error failure => exact congrArg some (failMetadata_project .codeNames environment.heap stack failure)
    | tryExcept plan next =>
      simp only [advanceIn, coreAdvance, State.project, Option.map_some]
      rw [afterTry_project, Try.run_project (left := tryOperations globals)
        (right := coreTryOperations globals)
        (try_eval_project globals) (fun _ => rfl) (fun _ => rfl) Snapshot.write_project]
      rfl
    | invoke callee arguments continuation =>
      simp only [advanceIn, coreAdvance, State.project, Option.map_some, ← evalCallWith_project]
      cases evalCallWith preparation globals environment.frame callee arguments environment.heap with
      | error failure reached => exact congrArg some (fail_project reached stack failure)
      | ok inputs reached =>
        obtain ⟨value, values⟩ := inputs
        let caller : Call.Saved Continuation := ⟨_, environment.frame, continuation⟩
        cases native : value.nativeCallable? with
        | some call =>
          simpa [Try.mapReached, native] using congrArg some (invokeNative_project reached caller stack values call)
        | none =>
          simp only [Try.mapReached, native]
          have agrees := Dispatch.dispatch_project rows value values reached caller stack
          rw [← agrees]
          cases Dispatch.dispatch rows value values reached caller stack with
          | ok active => exact congrArg (fun state => some (some (Event.enter value), state)) (enter_project active)
          | error failure => exact congrArg some (failDispatch_project reached stack failure)
  | delivering heap stack result => cases stack <;> rfl
  | receiving heap caller stack result =>
    cases result with
    | ok value =>
      cases continuation : caller.continuation with
      | none => simp [advanceIn, coreAdvance, State.project, continuation, Transition.project]
      | some resume =>
        obtain ⟨destination, body⟩ := resume
        cases destination with
        | store slot =>
          simpa only [advanceIn, coreAdvance, State.project, Option.map_some, continuation] using
            congrArg some (resumeStore_project ⟨heap, caller.frame⟩ slot value body stack)
        | discard =>
          simp [advanceIn, coreAdvance, State.project, continuation, Transition.project]
    | error failure => rfl
  | finished heap result => rfl
  | faulted heap stack failure => rfl

theorem projectionIn (rows : CodeRows) (globals : GlobalLookup) :
    Projection (presentedIn rows globals) (semanticIn rows.project globals) State.project id where
  sound {source label target} step := by
    change advanceIn rows globals source = some (label, target) at step
    apply coreStepIff.mpr
    rw [← advanceIn_project rows globals source, step]
    rfl
  readback {source label target} step := by
    have agrees := coreStepIff.mp step
    rw [← advanceIn_project rows globals source] at agrees
    cases found : advanceIn rows globals source with
    | none =>
      rw [found] at agrees
      cases agrees
    | some pair =>
      obtain ⟨action, successor⟩ := pair
      rw [found] at agrees
      have eq : (action, successor.project) = (label, target) := Option.some.inj agrees
      exact ⟨action, successor, found, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

theorem stepIn_iff {rows : CodeRows} {globals : GlobalLookup} {source : State} {label : Option Event} {target : CoreState} :
    (semanticIn rows.project globals).Tr source.project label target ↔
      ∃ successor, advanceIn rows globals source = some (label, successor) ∧ successor.project = target := by
  rw [(projectionIn rows globals).step_iff]
  constructor
  · rintro ⟨action, successor, moved, rfl, projected⟩
    exact ⟨successor, moved, projected⟩
  · rintro ⟨successor, moved, projected⟩
    exact ⟨label, successor, moved, rfl, projected⟩

theorem executionIn_readback {rows : CodeRows} {globals : GlobalLookup} {source : State} {labels : List (Option Event)}
    {target : CoreState} {states : List CoreState}
    (run : (semanticIn rows.project globals).Execution source.project labels target states) :
    ∃ final witnesses, (presentedIn rows globals).Execution source labels final witnesses ∧
      witnesses.map State.project = states ∧ final.project = target := by
  obtain ⟨final, labels', witnesses, lifted, labelsEq, statesEq, targetEq⟩ :=
    (projectionIn rows globals).execution_readback run rfl
  simp only [List.map_id] at labelsEq
  subst labels'
  exact ⟨final, witnesses, lifted, statesEq, targetEq⟩

theorem runPrefixIn_project (rows : CodeRows) (globals : GlobalLookup) (fuel : Nat) (source : State) :
    let next := runPrefixIn rows globals fuel source
    (next.1, next.2.project) = coreRunPrefix rows.project globals fuel source.project := by
  induction fuel generalizing source with
  | zero => rfl
  | succ fuel ih =>
    simp only [runPrefixIn, coreRunPrefix]
    rw [← advanceIn_project rows globals source]
    cases found : advanceIn rows globals source with
    | none => rfl
    | some next =>
      obtain ⟨label, target⟩ := next
      have agrees := ih target
      change (_, _) = (label.toList ++ (coreRunPrefix rows.project globals fuel target.project).1,
        (coreRunPrefix rows.project globals fuel target.project).2)
      rw [← agrees]

end Silmaril.Proofs.Languages.Python.Core.Closure.Finite.Executor
