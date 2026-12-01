module

public import Silmaril.Servers.Redis.ClockedTransaction.Overlap.Defs
public import Silmaril.Servers.Redis.ClockedTransaction.Wire.Defs
import Silmaril.Servers.Redis.ClockedTransaction.Wire.Thms
import Silmaril.Servers.Redis.ClockedTransaction.Thms
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Overlap.Clean
import Silmaril.Servers.Redis.ClockedSession.Wire.Thms
import Silmaril.Servers.Redis.Trace.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Overlap

open Silmaril.Servers.Redis hiding Reply Observation run
open Silmaril.Servers.Redis.ClockedTransaction
open Silmaril.Servers.Redis.ClockedTransaction.Overlap.Clean hiding Input
open Silmaril.Servers.Redis.Data (Limits)
open Silmaril.Servers.Redis.ClockedSession (Server)
open Silmaril.Servers.Redis.ClockedSession.Wire (Schedule call? shape)
open Silmaril.Servers.Redis.ListArgv (ascii)

private theorem control_fits (limits : Limits) (bound : 5 ≤ limits.maxBulkLen)
    (ctrl : WireExec.Control) (word : Bytes) (name : foldName word = ctrl.token) :
    ClockedArgv.Fits limits [word] := by
  have len : word.length ≤ 5 := by
    have equal := congrArg List.length name
    rw [show (foldName word).length = word.length by simp [foldName]] at equal
    cases ctrl <;> rw [equal] <;> decide
  simp [ClockedArgv.Fits, Resp.maxArgumentCount, len.trans bound]

private theorem control_parses (limits : Limits) (bound : 5 ≤ limits.maxBulkLen)
    (ctrl : WireExec.Control) (word : Bytes) (name : foldName word = ctrl.token) :
    ClockedTransaction.Wire.Parses limits [word]
      (match ctrl with | .multi => .multi | .exec => .exec) := by
  apply (ClockedTransaction.Wire.decode_iff ..).mp
  have fits := control_fits limits bound ctrl word name
  have noControl : ClockedSession.Wire.decodeControl [word] = none := by
    cases ctrl <;>
      simp [ClockedSession.Wire.decodeControl, WireExec.Control.token, name, ascii] <;> decide
  have route : ClockedArgv.route [word] = .expiry := by
    cases ctrl <;>
      simp [ClockedArgv.route, WireExec.Control.token, name, FoundationArgv.Name.token,
        SortedSetArgv.Scores.name?, SortedSetArgv.Scores.Name.token, SortedSetArgv.Count.token,
        SortedSetArgv.Name.token, ascii] <;> decide
  have invalid : Lifetime.Expiry.parse [word] = .error (.lifetime (.core .unsupportedCommand)) := by
    cases ctrl <;>
      simp [Lifetime.Expiry.parse, Lifetime.parse, Syntax.parse, Syntax.name?, CommandName.token,
        WireExec.Control.token, name, Lifetime.Expiry.Setter.token, Lifetime.Expiry.Query.token, ascii] <;> rfl
  have rejected : ClockedSession.Wire.decode limits [word] =
      .error (.inl (.expiry (.lifetime (.core .unsupportedCommand)))) := by
    simp [ClockedSession.Wire.decode, noControl, ClockedArgv.decode, fits, route, invalid,
      Except.map, Except.mapError]
  cases ctrl <;>
    simp [ClockedTransaction.Wire.decode, rejected, ClockedTransaction.Wire.classifyAdditional,
      WireExec.Control.token, name, ascii]
  decide

private theorem decodes_clean {limits : Limits} {client : Nat} {bytes : Bytes} {slots : List WireHistory.Slot}
    {history : History ClockedSession.Wire.Request}
    (h : WireHistory.DecodesWithAt limits.maxBulkLen (ClockedSession.Wire.Parses limits) client
      bytes slots history) :
    ClockedTransaction.Wire.Decodes limits client bytes slots
      (history.map (Invocation.map fun command => .command (.session command))) := by
  induction h with
  | nil => exact .nil
  | cons frame parsed tail ih =>
    exact .cons frame (Or.inl ⟨_, parsed, rfl⟩) ih

private theorem decodes_append {limits : Limits} {client : Nat} {bytes rest : Bytes}
    {slots more : List WireHistory.Slot} {history tail : History Action}
    (first : ClockedTransaction.Wire.Decodes limits client bytes slots history)
    (last : ClockedTransaction.Wire.Decodes limits client rest more tail) :
    ClockedTransaction.Wire.Decodes limits client (bytes ++ rest) (slots ++ more) (history ++ tail) := by
  induction first with
  | nil => exact last
  | cons frame parsed _ ih =>
    rw [List.append_assoc]
    exact .cons frame parsed ih

private theorem decodes_client_b3 {limits : Limits} (bound : 5 ≤ limits.maxBulkLen)
    {client : Nat} {bytes : Bytes} {layout : WireExec.Layout}
    {decoded : WireExec.Decoded ClockedSession.Wire.Request}
    (h : ClockedSession.Wire.Decodes limits client bytes layout decoded) :
    ClockedTransaction.Wire.Decodes limits client bytes layout.slots
      ((WireExec.Clocked.frames client decoded).map (Invocation.map liftAction)) := by
  cases h with
  | commands before =>
    rw [WireExec.Clocked.frames]
    simp only [Option.elim, List.map_nil, List.append_nil, List.map_map]
    exact decodes_clean before
  | transaction before multi fifo exec after =>
    obtain ⟨front, frontParsed, rfl⟩ := before
    obtain ⟨start, multiWord, multiFrame, multiName, rfl⟩ := multi
    obtain ⟨queued, fifoParsed, rfl⟩ := fifo
    obtain ⟨finish, execWord, execFrame, execName, rfl⟩ := exec
    simp only [WireExec.Clocked.frames, WireExec.Layout.slots, List.map_append, List.map_cons,
      List.map_map, List.cons_append, Option.elim, List.append_assoc]
    apply decodes_append (decodes_clean frontParsed)
    apply WireHistory.DecodesWithAt.cons multiFrame (control_parses limits bound .multi multiWord multiName)
    apply decodes_append (decodes_clean fifoParsed)
    apply WireHistory.DecodesWithAt.cons execFrame (control_parses limits bound .exec execWord execName)
    exact decodes_clean after

theorem framed_b3 {limits : Limits} (bound : 5 ≤ limits.maxBulkLen)
    {clients : List WireExec.ClientLog} {history : History ClockedSession.Wire.Action}
    (h : ClockedSession.Wire.Framed limits clients history) :
    ClockedTransaction.Wire.Framed limits (clients.map liftClientLog)
      (history.map (Invocation.map liftAction)) := by
  obtain ⟨order, logs, decoded, rfl⟩ := h
  refine ⟨by simpa [liftClientLog, List.map_map, Function.comp_def] using order.1,
    logs.map (List.map (Invocation.map liftAction)), ?_, by simp [List.map_flatten]⟩
  have seq := order.2
  clear order
  induction decoded with
  | nil => exact .nil
  | @cons log calls rest logs one _ ih =>
    obtain ⟨result, parses, rfl⟩ := one
    have earlier : log.layout.slots.Pairwise (fun a b => a.invoked < b.invoked) :=
      (seq log (by simp)).imp And.left
    exact .cons ⟨earlier, decodes_client_b3 bound parses⟩
      (ih (fun other mem => seq other (List.mem_cons_of_mem _ mem)))

private theorem mapped_order {history order : History ClockedSession.Wire.Action}
    (h : SCOrder history order) :
    SCOrder (history.map (Invocation.map liftAction)) (order.map (Invocation.map liftAction)) := by
  refine ⟨?_, h.2.1.map _, ?_⟩
  · simpa [History.Valid, List.flatMap_map, List.map_map, Function.comp_def, Invocation.map] using h.1
  · simpa [List.pairwise_map, Invocation.ClientBefore, Invocation.map] using h.2.2

private theorem liftInputs (tape : List ClockedSession.Wire.Input) :
    (tape.map liftInput).filterMap call? = (tape.filterMap call?).map (Invocation.map liftAction) ∧
    (tape.map liftInput).map shape = tape.map shape := by
  induction tape with
  | nil => simp
  | cons event rest ih => cases event <;> simp [liftInput, List.filterMap_cons, call?, shape, ih.1, ih.2]

theorem wireReplay_b3 {limits : Limits} (bound : 5 ≤ limits.maxBulkLen)
    {s : Server} {clients : List WireExec.ClientLog} {schedule : Schedule}
    {log : List ClockedSession.Wire.Observation} {final : ClockedSession.Wire.State}
    (h : ClockedSession.Wire.wireReplay limits s clients schedule log final) :
    ∃ choices : Schedule, choices.map shape = schedule.map shape ∧
      ClockedTransaction.Wire.runWire limits s (clients.map liftClientLog) choices =
        some (log.map liftObservation, liftState final) := by
  obtain ⟨history, order, events, framed, chosen, calls, positions, replay⟩ := h
  have accepted := (ClockedTransaction.run_iff ..).mp
    (replay_b3 replay)
  have ordering := mapped_order (Trace.scSchedule_sound chosen).1
  rw [← calls, ← (liftInputs events).1] at ordering
  obtain ⟨choices, shapeEq, ran⟩ :=
    ClockedTransaction.Wire.wireReplay_complete (framed_b3 bound framed) ordering accepted
  exact ⟨choices, shapeEq.trans ((liftInputs events).2.trans positions), ran⟩

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Overlap
