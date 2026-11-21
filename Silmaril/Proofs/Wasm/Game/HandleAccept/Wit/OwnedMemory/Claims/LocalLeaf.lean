module

public import Silmaril.Wasm.Game.HandleAccept.Wit.Stored.OwnedMemory.Claims.Core.Scheduled.PayloadLeaf.Local.Defs
public import Silmaril.Wasm.Game.HandleAccept.Wit.Stored.Endpoints.Record.CanonicalTree.Defs
public import Silmaril.Wasm.Component.Reference.Engine.Core3.Grows.Defs
import Silmaril.Wasm.Component.Reference.Canon.Prog.Thms
import Silmaril.Wasm.Component.Reference.Canon.Flat.Thms
import Silmaril.Wasm.Component.Reference.Machine.CoreGrowth.Thms
import Silmaril.Wasm.Game.HandleAccept.Wit.Stored.OwnedMemory.Claims.Core.Scheduled.PayloadLeaf.Thms

public section

namespace Silmaril.Proofs.Wasm.Game.HandleAccept.Wit.OwnedMemory.Claims.LocalLeaf

open Silmaril.Wasm Silmaril.Wasm.Component Silmaril.Wasm.Component.ABI Silmaril.Wasm.Component.Canon
  Silmaril.Wasm.Component.Engine Silmaril.Wasm.Component.Runtime Silmaril.Wasm.Component.Machine
  Silmaril.Wasm.Component.AsyncRef
open Silmaril.Wasm.Game.HandleAccept.Wit Silmaril.Wasm.Game.HandleAccept.Wit.Stored.Endpoints.RecordLower
open Silmaril.Wasm.Game.HandleAccept.Wit.Stored.OwnedMemory.Claims
open Silmaril.Wasm.Game.HandleAccept.Wit.Stored.OwnedMemory.Claims.Core.Scheduled

variable {E : CoreEngine} {Host Result : Type}

local notation "LocalProg" => Prog.Every (S := Eff E Host) LocalStoreOp

private theorem prepend_tau {outcome : Except TrapReason Result} {labels : List (Label E Host)}
    (localLabels : LocalLeafLabels outcome labels) : LocalLeafLabels outcome (.tau :: labels) := by
  cases outcome with
  | ok _ => exact localLabels
  | error _ =>
    obtain ⟨count, rfl⟩ := localLabels
    exact ⟨count + 1, by rw [List.replicate_succ, List.cons_append]⟩

private def ReplaysLocally (profile : ProfileKind) (ready : HostReady Host) (dispatch : Call E → P E Host (Ret E))
    (body : P E Host Result) (thread : Option ThreadId) (store : CStore E) (core : E.Store (CanonHost E)) : Prop :=
    ∃ (reached : CStore E) (reachedCore : E.Store (CanonHost E)) (outcome : Except TrapReason Result),
      ∀ (start : Config E Host) (finish : Result → P E Host (Ret E)) {frames rest},
        start.store = store → start.core = core →
        start.ctl = ⟨thread, .prog (body >>= finish), frames⟩ :: rest →
        ∃ labels, LocalLeafLabels outcome labels ∧ Steps profile ready dispatch start labels
          (localLeafEnd start start.host reached reachedCore thread frames rest finish outcome)

private theorem eval {profile : ProfileKind} {ready : HostReady Host} {dispatch : Call E → P E Host (Ret E)}
    {body : P E Host Result} (only : LocalProg body) (thread : Option ThreadId)
    (store : CStore E) (core : E.Store (CanonHost E)) :
    ReplaysLocally profile ready dispatch body thread store core := by
  induction only generalizing store core with
  | pure value =>
    refine ⟨store, core, .ok value, ?_⟩
    intro start finish frames rest sameStore sameCore focused
    subst store core
    refine ⟨[], rfl, ?_⟩
    have same : localLeafEnd start start.host start.store start.core thread frames rest finish (.ok value) = start := by
      simp only [localLeafEnd, show finish value = (.pure value : P E Host Result) >>= finish from rfl, ← focused]
    rw [same]
    exact .refl _
  | @op operation next allowed _ ih =>
    let body := (Prog.op (S := Eff E Host) operation next)
    have extend (answer : (Eff E Host).Resp operation) (updated : CStore E)
        (updatedCore : E.Store (CanonHost E))
        (take : ∀ (start : Config E Host) (finish : Result → P E Host (Ret E)) {frames rest},
          start.store = store → start.core = core → start.ctl = ⟨thread, .prog (body >>= finish), frames⟩ :: rest →
          Step profile ready dispatch start .tau
            { start with store := updated, core := updatedCore,
                         ctl := ⟨thread, .prog (next answer >>= finish), frames⟩ :: rest }) :
        ReplaysLocally profile ready dispatch body thread store core := by
      obtain ⟨reached, reachedCore, outcome, replay⟩ := ih answer updated updatedCore
      refine ⟨reached, reachedCore, outcome, ?_⟩
      intro start finish frames rest sameStore sameCore focused
      let middle := { start with store := updated, core := updatedCore,
                                 ctl := ⟨thread, .prog (next answer >>= finish), frames⟩ :: rest }
      obtain ⟨labels, localLabels, suffix⟩ := replay middle finish rfl rfl rfl
      refine ⟨.tau :: labels, prepend_tau localLabels, .cons (take start finish sameStore sameCore focused) ?_⟩
      cases outcome <;> exact suffix
    cases operation with
    | get =>
      exact extend store store core (by
        intro start finish frames rest sameStore sameCore focused
        subst store core
        exact .get focused)
    | modify update =>
      exact extend () (update store) core (by
        intro start finish frames rest sameStore sameCore focused
        subst store core
        exact .modify focused)
    | readCore =>
      exact extend (E.view core) store core (by
        intro start finish frames rest sameStore sameCore focused
        subst store core
        exact .readCore focused)
    | memWrite address ptr bytes =>
      exact extend () store ((E.memWrite? core address ptr bytes).getD core) (by
        intro start finish frames rest sameStore sameCore focused
        subst store core
        exact .memWrite focused)
    | currentThread =>
      exact extend thread store core (by
        intro start finish frames rest sameStore sameCore focused
        subst store core
        exact .currentThread focused)
    | trap reason =>
      refine ⟨store, core, .error reason, ?_⟩
      intro start finish frames rest sameStore sameCore focused
      subst store core
      exact ⟨[.trap reason], ⟨0, rfl⟩, .cons (.trap focused) (.refl _)⟩
    | _ => contradiction

private theorem localGet : LocalProg (getStore : P E Host (CStore E)) :=
  .op trivial (fun _ => .pure _)

private theorem localModify (update : CStore E → CStore E) : LocalProg (modifyStore (σ := Host) update) :=
  .op trivial (fun _ => .pure _)

private theorem localTrap (reason : TrapReason) : LocalProg (trap reason : P E Host Result) :=
  .op trivial (fun answer => nomatch answer)

private theorem localOrTrap (reason : TrapReason) (value : Option Result) :
    LocalProg (orTrap reason value : P E Host Result) := by
  cases value
  · exact localTrap reason
  · exact .pure _

private theorem localInst (inst : InstId) : LocalProg (getInst inst : P E Host InstState) := by
  unfold getInst getObj
  refine localGet.bind fun store => ?_
  cases ArenaField.insts.get? store inst
  · exact localTrap _
  · exact .pure _

private theorem localAdd (inst : InstId) (entry : HandleEntry) :
    LocalProg (handlesAdd inst entry : P E Host Nat) := by
  unfold handlesAdd
  refine (localInst inst).bind fun state => ?_
  split
  · exact localTrap _
  · exact (localModify _).bind (fun _ => .pure _)

private theorem localOwn (limits : Component.Limits) (cx : LiftLowerContext E) (rt : RtId) (rep : Nat) :
    LocalProg (lowerOwn limits cx rt rep : P E Host Nat) :=
  localGet.bind fun _ => (localModify _).bind fun _ => localAdd cx.inst _

private theorem localEnd (limits : Component.Limits) (kind : EndKind) (cx : LiftLowerContext E) (id : EndId) :
    LocalProg (lowerAsyncValue limits kind cx id : P E Host Nat) :=
  (localModify _).bind fun _ => (localAdd cx.inst _).bind fun _ => (localModify _).bind fun _ => .pure _

private theorem localWord (cx : LiftLowerContext E) (word : Nat) (ptr : Nat) :
    LocalProg (storeInt cx word ptr 4 : P E Host Unit) := by
  unfold storeInt writeMem memAddr
  have localRead : LocalProg (readCore : P E Host _) := .op trivial (fun _ => .pure _)
  refine (localOrTrap _ _).bind fun address => localRead.bind fun view => ?_
  split
  · exact localTrap _
  · exact .op trivial (fun _ => .pure _)

theorem localHandle (limits : Component.Limits) (quirks : Quirks) (cx : LiftLowerContext E)
    (width : AddrType) (item : Field) (output : Stored.Lower.Output) (handle : CanonicalHandle item) :
    LocalProg (CanonicalTree.leaf limits quirks cx width item output : P E Host output.Result) := by
  cases item with
  | owner receipt =>
    have lower := localOwn (Host := Host) limits cx receipt.1 receipt.2.representation
    cases output with
    | memory ptr =>
      simp only [CanonicalTree.leaf, Field.type, Field.value, store]
      exact lower.bind fun word => localWord cx word ptr
    | flat => exact lower.bind fun _ => .pure _
  | endpoint channel element id =>
    cases channel <;> cases output
    · rename_i ptr
      simp only [CanonicalTree.leaf, Field.type, Field.value, Stored.Endpoints.ListLower.endpointType, store]
      exact (localEnd limits .readableStream cx id).bind fun word => localWord cx word ptr
    · exact (localEnd limits .readableStream cx id).bind fun _ => .pure _
    · rename_i ptr
      simp only [CanonicalTree.leaf, Field.type, Field.value, Stored.Endpoints.ListLower.endpointType, store]
      exact (localEnd limits .readableFuture cx id).bind fun word => localWord cx word ptr
    · exact (localEnd limits .readableFuture cx id).bind fun _ => .pure _
  | context id =>
    cases output with
    | memory ptr =>
      simp only [CanonicalTree.leaf, Field.type, Field.value, store]
      exact (localAdd cx.inst (.errCtx id)).bind fun word => localWord cx word ptr
    | flat => exact (localAdd cx.inst (.errCtx id)).bind fun _ => .pure _
  | _ => contradiction

variable {grow : SingleThreaded.GrowOracle} {sig : Stored.Signature}
  {profile : ProfileKind} {ready : HostReady (HostState sig)}
  {dispatch : Call (core3 grow) → Session grow sig (Ret (core3 grow))}

private theorem chain {before middle after : Config (core3 grow) (HostState sig)} {front back}
    (left : Steps profile ready dispatch before front middle) (right : Steps profile ready dispatch middle back after) :
    Steps profile ready dispatch before (front ++ back) after := by
  induction left with
  | refl => exact right
  | cons step _ ih => exact .cons step (ih right)

theorem compare {checked canonical : Config (core3 grow) (HostState sig)}
    (sameStore : checked.store = canonical.store) (sameCore : checked.core = canonical.core)
    (destination : RecordDestination) (inst : InstId)
    (item : Field) (handle : CanonicalHandle item) (index : Nat) (output : Stored.Lower.Output)
    (checkNext : Except Stored.Endpoints.RecordLower.Issue output.Result → Session grow sig (Ret (core3 grow)))
    (canonNext : output.Result → Session grow sig (Ret (core3 grow))) {thread checkFrames checkRest canonFrames canonRest}
    (checkAt : checked.ctl = ⟨thread, .prog (Record.Effects.checkedLeaf recordClaims Component.Limits.spec Quirks.none
      (destination.context inst) destination.width item index output >>= checkNext), checkFrames⟩ :: checkRest)
    (canonAt : canonical.ctl = ⟨thread, .prog (CanonicalTree.leaf Component.Limits.spec Quirks.none
      (destination.context inst) destination.width item output >>= canonNext), canonFrames⟩ :: canonRest) :
    match liveLeafPlan checked.store checked.host.writer index item with
    | .error issue => ∃ labels, (∀ label ∈ labels, label = .tau) ∧ Steps profile ready dispatch checked labels
        { checked with ctl := ⟨thread, .prog (checkNext (.error issue)), checkFrames⟩ :: checkRest }
    | .ok plan =>
      let host := plan.elim checked.host (fun spend => { checked.host with writer := spend.apply checked.host.writer })
      ∃ reached reachedCore outcome leading checkLabels canonLabels,
        Core3.Grows canonical.core reachedCore ∧
        (∀ label ∈ leading, label = .tau) ∧ LocalLeafLabels outcome checkLabels ∧ LocalLeafLabels outcome canonLabels ∧
        Steps profile ready dispatch checked (leading ++ checkLabels)
          (localLeafEnd checked host reached reachedCore thread checkFrames checkRest (fun result => checkNext (.ok result)) outcome) ∧
        Steps profile ready dispatch canonical canonLabels
          (localLeafEnd canonical canonical.host reached reachedCore thread canonFrames canonRest canonNext outcome) := by
  let body := (CanonicalTree.leaf Component.Limits.spec Quirks.none (destination.context inst)
    destination.width item output : Session grow sig output.Result)
  obtain ⟨guardLabels, guardSilent, guardSteps⟩ := RecordDestination.checked_leaf_prefix
    (profile := profile) (ready := ready) (dispatch := dispatch) checked destination inst item index output checkNext checkAt
  cases verdict : liveLeafPlan checked.store checked.host.writer index item with
  | error issue =>
    exact ⟨guardLabels, guardSilent, by simpa only [verdict] using guardSteps⟩
  | ok plan =>
    let host := plan.elim checked.host (fun spend => { checked.host with writer := spend.apply checked.host.writer })
    let checkedNext := { checked with host, ctl := ⟨thread, .prog (body >>= fun result => checkNext (.ok result)),
      checkFrames⟩ :: checkRest }
    have prefixSteps : Steps profile ready dispatch checked guardLabels checkedNext := by
      cases plan <;> simpa only [verdict, checkedNext, host, body, Option.elim] using guardSteps
    obtain ⟨reached, reachedCore, outcome, replay⟩ := eval (profile := profile) (ready := ready) (dispatch := dispatch)
      (localHandle Component.Limits.spec Quirks.none (destination.context inst) destination.width item output handle)
      thread checked.store checked.core
    obtain ⟨checkLabels, checkTrace, checkRun⟩ := replay checkedNext (fun result => checkNext (.ok result))
      (frames := checkFrames) (rest := checkRest) rfl rfl rfl
    obtain ⟨canonLabels, canonTrace, canonRun⟩ := replay canonical canonNext sameStore.symm sameCore.symm canonAt
    have growth := (CoreGrowthSteps.of_steps canonRun).grows
    have grown : Core3.Grows canonical.core reachedCore := by cases outcome <;> exact growth
    refine ⟨reached, reachedCore, outcome, guardLabels, checkLabels, canonLabels, grown,
      guardSilent, checkTrace, canonTrace, ?_, canonRun⟩
    cases outcome <;> exact chain prefixSteps checkRun

end Silmaril.Proofs.Wasm.Game.HandleAccept.Wit.OwnedMemory.Claims.LocalLeaf
