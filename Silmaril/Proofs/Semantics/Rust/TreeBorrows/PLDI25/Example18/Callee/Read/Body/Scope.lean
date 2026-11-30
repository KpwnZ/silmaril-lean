module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Entry (ownCall initCall)
open OpenCall (Program ScalarRel)

private theorem private_before {view : HeapletView} {owners : CallMap} {fresh : CallId} {loc : Location}
    (privateAfter : view.privateAt (ownCall owners fresh []) loc) : view.privateAt owners loc := by
  rcases privateAfter with localByte | ⟨call, tag, payload, active, lookup, member⟩
  · exact .inl localByte
  · by_cases new : call = fresh
    · have empty : [] = payload := by simpa [ownCall, new] using lookup
      rw [← empty] at member
      cases member
    · exact .inr ⟨call, tag, payload, active, by simpa [ownCall, new] using lookup, member⟩

theorem explicit_child_open_core {programT programS : Program} {writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State}
    (world : Callee.World writes rel view owners call tag cell loc phase t s)
    (wfT : Source.StateWF t)
    (framesT framesS : List Source.Frame) :
    Entry.Scheduled.Step programT t (Source.fill framesT .initCall)
      (asThread (Source.fill framesT (.val [.callId s.nextCall]))) (initCall t) ∧
    Entry.Scheduled.Step programS s (Source.fill framesS .initCall)
      (asThread (Source.fill framesS (.val [.callId s.nextCall]))) (initCall s) ∧
    Callee.World writes rel view (ownCall owners s.nextCall []) call tag cell loc phase (initCall t) (initCall s) ∧
    Entry.FreshEntryCall (ownCall owners s.nextCall []) (initCall s) s.nextCall ∧
    call ≠ s.nextCall ∧
    (¬ Concurrent.Reducible (Activation.Step programT) t (Source.fill framesT .initCall)) ∧
    Source.StateWF (initCall t) := by
  have before := world.framed.related
  have wfS := world.framed.wf
  obtain ⟨_, _, openedT, openedS, related, fresh⟩ :=
    Entry.start_entry_call_core (programT := programT) (programS := programS) before wfT wfS
  have parentLive : call ∈ s.calls := before.calls.symm ▸ before.live call _ world.framed.frame.token
  have apart := Nat.ne_of_lt (wfS.metadata.callsFresh call parentLive)
  have kept : OpenCall.Frame view (ownCall owners s.nextCall []) call tag cell loc phase (initCall t) (initCall s) :=
    { world.framed.frame with token := by simpa [ownCall, apart] using world.framed.frame.token }
  have opened := Entry.Scheduled.init_call_focus (program := programT) t framesT
  refine ⟨by simpa only [← before.nextCall] using opened.1,
    (Entry.Scheduled.init_call_focus s framesS).1, ⟨⟨related, openedS, kept⟩, ?_⟩, fresh, apart, opened.2, openedT⟩
  intro p hp
  let old := world.writes p hp
  obtain ⟨_, atT, fixedT⟩ := old.treeT
  obtain ⟨_, atS, fixedS⟩ := old.treeS
  exact ⟨old.size, old.outside, fun h => old.writable (private_before h), old.allocatedT, old.allocatedS,
    ⟨_, atT, (Entry.write_after_init wfT atT).trans fixedT⟩,
    ⟨_, atS, (Entry.write_after_init wfS atS).trans fixedS⟩⟩

theorem explicit_child_open {programT programS : Program} {writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {call : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State}
    (world : Callee.World writes rel view owners call tag cell loc phase t s)
    (wfT : Source.StateWF t) (_bound : Entry.OwnersBelow owners s.nextTag)
    (framesT framesS : List Source.Frame) :
    Entry.Scheduled.Step programT t (Source.fill framesT .initCall)
      (asThread (Source.fill framesT (.val [.callId s.nextCall]))) (initCall t) ∧
    Entry.Scheduled.Step programS s (Source.fill framesS .initCall)
      (asThread (Source.fill framesS (.val [.callId s.nextCall]))) (initCall s) ∧
    Callee.World writes rel view (ownCall owners s.nextCall []) call tag cell loc phase (initCall t) (initCall s) ∧
    Entry.FreshEntryCall (ownCall owners s.nextCall []) (initCall s) s.nextCall ∧
    call ≠ s.nextCall ∧
    ¬ Concurrent.Reducible (Activation.Step programT) t (Source.fill framesT .initCall) := by
  obtain ⟨target, source, held, fresh, different, outside, _⟩ := explicit_child_open_core world wfT framesT framesS
  exact ⟨target, source, held, fresh, different, outside⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body
