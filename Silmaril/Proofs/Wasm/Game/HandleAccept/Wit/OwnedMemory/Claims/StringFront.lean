module

public import Silmaril.Wasm.Game.HandleAccept.Wit.Stored.OwnedMemory.Claims.Core.Scheduled.PayloadPrefix.Defs
import Silmaril.Wasm.Component.Reference.Machine.CoreGrowth.Thms
import Silmaril.Wasm.Component.Reference.Canon.Prog.Thms
import Silmaril.Wasm.Component.Reference.Canon.Strings.Thms

public section

namespace Silmaril.Proofs.Wasm.Game.HandleAccept.Wit.OwnedMemory.Claims.StringFront

open Silmaril.Wasm Silmaril.Wasm.Component Silmaril.Wasm.Component.ABI Silmaril.Wasm.Component.Canon
  Silmaril.Wasm.Component.Engine Silmaril.Wasm.Component.Runtime Silmaril.Wasm.Component.Machine
open Silmaril.Wasm.Execution.Core
open Silmaril.Wasm.Game.HandleAccept.Wit
open Silmaril.Wasm.Game.HandleAccept.Wit.Stored.Endpoints
open Silmaril.Wasm.Game.HandleAccept.Wit.Stored.OwnedMemory.Claims.Core.Scheduled
open Silmaril.Wasm.Game.HandleAccept.Wit.Stored.OwnedMemory.Claims.Core.Scheduled.PayloadPrefix

variable {E : CoreEngine} {grow : SingleThreaded.GrowOracle} {Host Result : Type}

theorem factor (cx : LiftLowerContext E) (ptr : Nat) (steps : List StoreStep) :
    ((stringFront cx ptr steps : P E Host (StringFront steps.length)) >>= StringFront.remaining cx) = runStoreSteps cx ptr steps := by
  induction steps generalizing ptr with
  | nil => rfl
  | cons action rest ih =>
    have remaining (front : StringFront rest.length) :
        (StringFront.remaining (Host := Host) cx front.weaken) = front.remaining cx := by
      cases front <;> rfl
    have tail (next : Nat) : Prog.bind (stringFront cx next rest : P E Host (StringFront rest.length)) (StringFront.remaining cx) =
        runStoreSteps cx next rest := ih next
    cases action with
    | allocate | reallocate => rfl
    | _ => simp only [stringFront, Prog.bind_eq, Prog.bind_assoc, Prog.pure_eq, Prog.pure_bind', remaining, runStoreSteps_cons, tail]

private def LocalOp : Op (core3 grow) Host → Prop
  | .readCore | .trap _ => True
  | .memWrite memory ptr bytes => ∀ core : (core3 grow).Store (CanonHost (core3 grow)),
      Core3.Grows core (((core3 grow).memWrite? core memory ptr bytes).getD core)
  | _ => False

local notation "Closed" => Prog.Every (S := Eff (core3 grow) Host) LocalOp

private theorem closedView : Closed (readCore : P (core3 grow) Host _) := .op trivial (fun _ => .pure _)

private theorem closedTrap (reason : TrapReason) : Closed (trap reason : P (core3 grow) Host Result) :=
  .op trivial (fun answer => nomatch answer)

private theorem closedOrTrap (reason : TrapReason) (value : Option Result) :
    Closed (orTrap reason value : P (core3 grow) Host Result) := by
  cases value
  · exact closedTrap reason
  · exact .pure _

private theorem closedRead (cx : LiftLowerContext (core3 grow)) (ptr size : Nat) :
    Closed (readMem cx ptr size : P (core3 grow) Host ByteArray) := by
  unfold readMem memAddr
  exact (closedOrTrap .noMemory cx.opts.memory).bind fun memory => closedView.bind fun view =>
    closedOrTrap .outOfBounds (view.memRead? memory ptr size)

private theorem closedWrite (cx : LiftLowerContext (core3 grow)) (ptr : Nat) (data : ByteArray) :
    Closed (writeMem cx ptr data : P (core3 grow) Host Unit) := by
  unfold writeMem memAddr
  refine (closedOrTrap .noMemory cx.opts.memory).bind fun memory => closedView.bind fun view => ?_
  cases view.memWriteOk memory ptr data
  · exact closedTrap _
  · exact .op (fun atStore => writeMemSt_grows atStore memory ptr data) (fun _ => .pure _)

private theorem closedTrapIf (condition : Bool) (reason : TrapReason) :
    Closed (trapIf condition reason : P (core3 grow) Host Unit) := by
  cases condition
  · exact .pure _
  · exact closedTrap reason

private theorem closedAction (cx : LiftLowerContext (core3 grow)) (ptr : Nat) (action : StoreStep)
    (localAction : LocalStringStep action) : Closed (runStoreStep cx ptr action : P (core3 grow) Host Nat) := by
  cases action with
  | allocate | reallocate => cases localAction
  | trapIfMisaligned alignment =>
    exact (closedTrapIf (decide (ptr ≠ alignTo ptr alignment)) .unalignedPointer).bind (fun _ => .pure _)
  | trapIfOutOfBounds size =>
    unfold runStoreStep checkInBounds memLen memAddr
    simp only [Prog.bind_eq, Prog.bind_assoc]
    exact (closedOrTrap .noMemory cx.opts.memory).bind fun memory => closedView.bind fun view =>
      (closedOrTrap (.internal "dangling memory address") (view.memSize? memory)).bind fun bytes =>
        (closedTrapIf (decide (ptr + size > bytes)) .outOfBounds).bind (fun _ => .pure _)
  | write offset data => exact (closedWrite cx (ptr + offset) data.toByteArray).bind (fun _ => .pure _)
  | inflateLatin1 size => exact (closedRead cx ptr (2 * size)).bind fun data =>
    (closedWrite cx ptr (memInflateLatin1 data.toList 0 size).toByteArray).bind (fun _ => .pure _)
  | deflateUtf16 size => exact (closedRead cx ptr (2 * size)).bind fun data =>
    (closedWrite cx ptr (memDeflateUtf16 data.toList 0 size).toByteArray).bind (fun _ => .pure _)

private theorem closedFront (cx : LiftLowerContext (core3 grow)) (ptr : Nat) (steps : List StoreStep) :
    Closed (stringFront cx ptr steps : P (core3 grow) Host (StringFront steps.length)) := by
  induction steps generalizing ptr with
  | nil => exact .pure _
  | cons action rest ih =>
    have nextClosed (next : Nat) : Closed ((stringFront cx next rest : P _ Host _) >>= fun front => pure front.weaken) :=
      (ih next).bind (fun _ => .pure _)
    cases action with
    | allocate | reallocate => exact .pure _
    | trapIfMisaligned alignment => exact (closedAction cx ptr (.trapIfMisaligned alignment) trivial).bind nextClosed
    | trapIfOutOfBounds size => exact (closedAction cx ptr (.trapIfOutOfBounds size) trivial).bind nextClosed
    | write offset data => exact (closedAction cx ptr (.write offset data) trivial).bind nextClosed
    | inflateLatin1 size => exact (closedAction cx ptr (.inflateLatin1 size) trivial).bind nextClosed
    | deflateUtf16 size => exact (closedAction cx ptr (.deflateUtf16 size) trivial).bind nextClosed

private theorem closedTail (cx : LiftLowerContext (core3 grow)) (width : AddrType) (output : Stored.Lower.Output)
    (plan : StorePlan) (ptr : Nat) : Closed (stringPlanTail cx width output plan ptr : P (core3 grow) Host output.Result) := by
  cases output with
  | flat => exact .pure _
  | memory address =>
    have size : Closed (ptrSize cx : P (core3 grow) Host Nat) := closedView.bind (fun _ => .pure _)
    exact size.bind fun bytes => (closedWrite cx address (strWordBytes bytes ptr)).bind fun _ =>
      closedWrite cx (address + bytes) (strWordBytes bytes plan.taggedCodeUnits)

variable {profile : ProfileKind} {ready : HostReady Host}
  {dispatch : Call (core3 grow) → P (core3 grow) Host (Ret (core3 grow))}

private theorem prepend {left right left' right' : Config (core3 grow) Host} {check canon}
    {checkNext canonNext : Result → P (core3 grow) Host (Ret (core3 grow))}
    (leftGrows : CoreUpdateGrows left) (rightGrows : CoreUpdateGrows right)
    (leftStep : Step profile ready dispatch left .tau left') (rightStep : Step profile ready dispatch right .tau right')
    (leftHost : left'.host = left.host) (rightHost : right'.host = right.host)
    (leftEnd : ∀ reached : StorePair (core3 grow), ∀ outcome,
      localLeafEnd left' left.host reached.1 reached.2 check.thread check.frames check.rest checkNext outcome =
        localLeafEnd left left.host reached.1 reached.2 check.thread check.frames check.rest checkNext outcome)
    (rightEnd : ∀ reached : StorePair (core3 grow), ∀ outcome,
      localLeafEnd right' right.host reached.1 reached.2 canon.thread canon.frames canon.rest canonNext outcome =
        localLeafEnd right right.host reached.1 reached.2 canon.thread canon.frames canon.rest canonNext outcome)
    (next : StringLocalCut profile ready dispatch left' right' check canon checkNext canonNext) :
    StringLocalCut profile ready dispatch left right check canon checkNext canonNext := by
  obtain ⟨store, outcome, labels, observed, lhs, rhs⟩ := next
  rw [leftHost, leftEnd store outcome] at lhs
  rw [rightHost, rightEnd store outcome] at rhs
  refine ⟨store, outcome, .tau :: labels, ?_, .cons leftGrows leftStep lhs, .cons rightGrows rightStep rhs⟩
  cases outcome with
  | ok value => exact observed
  | error reason =>
    obtain ⟨count, rfl⟩ := observed
    exact ⟨count + 1, rfl⟩

private theorem closedCut {body : P (core3 grow) Host Result} (closed : Closed body)
    (left right : Config (core3 grow) Host) (check canon : Cursor (E := core3 grow) Host)
    (checkNext canonNext : Result → P (core3 grow) Host (Ret (core3 grow)))
    (same : storePair left = storePair right) (checkAt : left.ctl = check.control (body >>= checkNext))
    (canonAt : right.ctl = canon.control (body >>= canonNext)) :
    StringLocalCut profile ready dispatch left right check canon checkNext canonNext := by
  induction closed generalizing left right with
  | pure value =>
    refine ⟨storePair right, .ok value, [], rfl, ?_, ?_⟩
    · have sameStore : left.store = right.store := congrArg Prod.fst same
      have sameCore : left.core = right.core := congrArg Prod.snd same
      have ends : localLeafEnd left left.host right.store right.core check.thread check.frames check.rest checkNext (.ok value) = left := by
        cases left
        simp_all [localLeafEnd, Cursor.control]
      simpa only [storePair, ends] using (CoreGrowthSteps.refl (profile := profile) (ready := ready) (dispatch := dispatch) left)
    · have ends : localLeafEnd right right.host right.store right.core canon.thread canon.frames canon.rest canonNext (.ok value) = right := by
        cases right
        simp_all [localLeafEnd, Cursor.control]
      simpa only [storePair, ends] using (CoreGrowthSteps.refl (profile := profile) (ready := ready) (dispatch := dispatch) right)
  | @op effect continuation admitted _ ih =>
    cases effect with
    | readCore =>
      refine prepend (by simp [CoreUpdateGrows, CoreOpGrows, checkAt, Cursor.control, Prog.bind])
        (by simp [CoreUpdateGrows, CoreOpGrows, canonAt, Cursor.control, Prog.bind]) (.readCore checkAt) (.readCore canonAt) rfl rfl
        (fun _ result => by cases result <;> rfl) (fun _ result => by cases result <;> rfl) ?_
      exact ih ((core3 grow).view right.core) _ _ same
        (congrArg (fun core => check.control (continuation ((core3 grow).view core) >>= checkNext))
          (congrArg Prod.snd same)) rfl
    | memWrite memory ptr bytes =>
      refine prepend (by simpa only [CoreUpdateGrows, CoreOpGrows, LocalOp, checkAt, Cursor.control, Prog.bind_eq, Prog.bind] using admitted)
        (by simpa only [CoreUpdateGrows, CoreOpGrows, LocalOp, canonAt, Cursor.control, Prog.bind_eq, Prog.bind] using admitted)
        (.memWrite checkAt) (.memWrite canonAt) rfl rfl (fun _ result => by cases result <;> rfl)
        (fun _ result => by cases result <;> rfl) ?_
      exact ih () _ _ (congrArg (fun store : StorePair (core3 grow) =>
        (store.1, ((core3 grow).memWrite? store.2 memory ptr bytes).getD store.2)) same) rfl rfl
    | trap reason =>
      refine ⟨storePair right, .error reason, [.trap reason], ⟨0, rfl⟩, ?_, ?_⟩
      · rw [← same]
        exact .cons (by simp [CoreUpdateGrows, CoreOpGrows, checkAt, Cursor.control, Prog.bind]) (.trap checkAt) (.refl _)
      · exact .cons (by simp [CoreUpdateGrows, CoreOpGrows, canonAt, Cursor.control, Prog.bind]) (.trap canonAt) (.refl _)
    | _ => contradiction

theorem cut (cx : LiftLowerContext (core3 grow)) (ptr : Nat) (steps : List StoreStep)
    (left right : Config (core3 grow) Host) (check canon : Cursor (E := core3 grow) Host)
    (checkNext canonNext : Nat → P (core3 grow) Host (Ret (core3 grow))) (same : storePair left = storePair right)
    (checkAt : left.ctl = check.control (runStoreSteps cx ptr steps >>= checkNext))
    (canonAt : right.ctl = canon.control (runStoreSteps cx ptr steps >>= canonNext)) :
    StringLocalCut profile ready dispatch left right check canon
      (fun front : StringFront steps.length => front.remaining cx >>= checkNext)
      (fun front : StringFront steps.length => front.remaining cx >>= canonNext) := by
  apply closedCut (closedFront cx ptr steps) left right check canon _ _ same
  · simpa only [Prog.bind_eq, Prog.bind_assoc] using checkAt.trans
      (congrArg (fun body => check.control (body >>= checkNext)) (factor (Host := Host) cx ptr steps).symm)
  · simpa only [Prog.bind_eq, Prog.bind_assoc] using canonAt.trans
      (congrArg (fun body => canon.control (body >>= canonNext)) (factor (Host := Host) cx ptr steps).symm)

theorem descriptor (cx : LiftLowerContext (core3 grow)) (width : AddrType) (output : Stored.Lower.Output)
    (plan : StorePlan) (ptr : Nat) (left right : Config (core3 grow) Host) (check canon : Cursor (E := core3 grow) Host)
    (checkNext canonNext : output.Result → P (core3 grow) Host (Ret (core3 grow))) (same : storePair left = storePair right)
    (checkAt : left.ctl = check.control (stringPlanTail cx width output plan ptr >>= checkNext))
    (canonAt : right.ctl = canon.control (stringPlanTail cx width output plan ptr >>= canonNext)) :
    StringLocalCut profile ready dispatch left right check canon checkNext canonNext :=
  closedCut (closedTail cx width output plan ptr) left right check canon checkNext canonNext same checkAt canonAt

theorem collectionDescriptor (cx : LiftLowerContext (core3 grow)) (width : AddrType) (output : Stored.Lower.Output)
    (ptr count : Nat) (left right : Config (core3 grow) Host) (check canon : Cursor (E := core3 grow) Host)
    (checkNext canonNext : output.Result → P (core3 grow) Host (Ret (core3 grow))) (same : storePair left = storePair right)
    (checkAt : left.ctl = check.control (ListLower.publish cx width ptr count output >>= checkNext))
    (canonAt : right.ctl = canon.control (ListLower.publish cx width ptr count output >>= canonNext)) :
    StringLocalCut profile ready dispatch left right check canon checkNext canonNext := by
  have localProgram : Closed (ListLower.publish cx width ptr count output : P (core3 grow) Host output.Result) := by
    cases output with
    | flat => exact .pure _
    | memory address =>
      have size : Closed (ptrSize cx : P (core3 grow) Host Nat) := closedView.bind (fun _ => .pure _)
      exact size.bind fun bytes => (closedWrite cx address (intToLE bytes ptr)).bind fun _ =>
        closedWrite cx (address + bytes) (intToLE bytes count)
  exact closedCut localProgram left right check canon checkNext canonNext same checkAt canonAt

end Silmaril.Proofs.Wasm.Game.HandleAccept.Wit.OwnedMemory.Claims.StringFront
