module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry

/-- The paired literal InitCall steps produce a live empty token and a call
with no old operational protectors. Both whole-state and owner validity
facts survive the call opening. -/
theorem start_entry_call {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} (related : StateRel scalarRel view owners t s)
    (wfT : Source.StateWF t) (wfS : Source.StateWF s) (bound : OwnersBelow owners s.nextTag) :
    Source.PrimStep (Head programT) .initCall t (.val [.callId s.nextCall]) (initCall t) [] ∧
    Source.PrimStep (Head programS) .initCall s (.val [.callId s.nextCall]) (initCall s) [] ∧
    Source.StateWF (initCall t) ∧ Source.StateWF (initCall s) ∧
    StateRel scalarRel view (ownCall owners s.nextCall []) (initCall t) (initCall s) ∧
    FreshEntryCall (ownCall owners s.nextCall []) (initCall s) s.nextCall ∧
    OwnersBelow (ownCall owners s.nextCall []) (initCall s).nextTag :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.start_entry_call related wfT wfS bound

/-- The physical opening and empty owner extension only use well-formed state
and the state relation. Bounds on existing payloads are carried separately. -/
theorem start_entry_call_core {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} (related : StateRel scalarRel view owners t s)
    (wfT : Source.StateWF t) (wfS : Source.StateWF s) :
    Source.PrimStep (Head programT) .initCall t (.val [.callId s.nextCall]) (initCall t) [] ∧
    Source.PrimStep (Head programS) .initCall s (.val [.callId s.nextCall]) (initCall s) [] ∧
    Source.StateWF (initCall t) ∧ Source.StateWF (initCall s) ∧
    StateRel scalarRel view (ownCall owners s.nextCall []) (initCall t) (initCall s) ∧
    FreshEntryCall (ownCall owners s.nextCall []) (initCall s) s.nextCall :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.start_entry_call_core related wfT wfS

/-- Well-formed metadata keeps every pending protector below the next call ID. -/
theorem next_call_no_protector {s : Sparse.State} (wf : Source.StateWF s) : NoProtector s s.nextCall :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.next_call_no_protector wf

/-- Opening the fresh call does not change access checks on old allocations. -/
theorem write_after_init {s : Sparse.State} {p : Sparse.Place} {tree : Sparse.Tree}
    (wf : Source.StateWF s) (lookup : s.blocks p.location.1 = some tree) :
    ProtectedWrite.write tree (initCall s).calls p = ProtectedWrite.write tree s.calls p :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.write_after_init wf lookup

/-- A successful literal mutable one-scalar retag under an operationally
fresh call creates a strong Reserved tag whose exact initialized footprint
is the retagged byte. The old allocation can have arbitrary aliases. -/
theorem retag_reserved_runtime {s next : Sparse.State} {loc : Location} {call : CallId}
    {old : Sparse.NumericTag} {tree : Sparse.Tree} {parent : Sparse.Item}
    (lookup : s.blocks loc.1 = some tree)
    (found : tree.find? (fun item => item.info.tag == old) = some parent)
    (fresh : NoProtector s call) (run : retag s loc old call = some next) :
    ReservedRetag next call (parent.info.path ++ [s.nextTag]) loc :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.retag_reserved_runtime lookup found fresh run

/-- Replay the paired one-scalar retag on a common root, before any
pointer writeback. The returned runtime footprint is exact on both sides. -/
theorem retag_common_root {rel : OpenCall.ScalarRel} {view : HeapletView}
    {owners : CallMap} {t s : Sparse.State} {loc : Location} {call : CallId}
    {old : Sparse.NumericTag} {root : Sparse.Item}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (lookupT : t.blocks loc.1 = some [root]) (lookupS : s.blocks loc.1 = some [root])
    (rootTag : root.info.tag = old) (allocated : (s.heap loc).isSome = true)
    (opened : FreshEntryCall owners s call) (freshT : NoProtector t call)
    (bound : OwnersBelow owners s.nextTag) :
    let t' := retagRoot t loc old call root
    let s' := retagRoot s loc old call root
    let path := [old, s.nextTag]
    retag t loc old call = some t' ∧ retag s loc old call = some s' ∧
    StateRel rel view (ownCall owners call [(path, loc)]) t' s' ∧
    Source.StateWF t' ∧ Source.StateWF s' ∧
    ReservedRetag t' call path loc ∧ ReservedRetag s' call path loc ∧
    root.info.path = [old] ∧ root.info.protector = none ∧
    root.entries loc.2 = some ⟨.initialized, .active⟩ :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.retag_common_root
    related wfT wfS lookupT lookupS rootTag allocated opened freshT bound

/-- Realized ancestry and the fresh numeric tag identify all retained items
after the root and new child as cousins of the new child. -/
theorem retag_replay_cousins {before after : Sparse.State} {loc : Location}
    {old via : Sparse.NumericTag} {call : CallId} (wf : Source.StateWF before)
    (fresh : before.nextTag = via) (replay : RetagReplay before after loc old via call) :
    Activation.CousinAllocation after loc old via call :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.retag_replay_cousins wf fresh replay

/-- Replay the literal paired copy, function-entry retag, writeback and
let with stable old aliases. The Reserved frame retains the exact new
protector footprint and the two ordered trees retain every old item. -/
theorem retag_setup_reserved_with_aliases {programT programS : OpenCall.Program} {scalarRel : OpenCall.ScalarRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State} {loc : Location}
    {old : Sparse.NumericTag} {cell : Sparse.Place} {call : CallId}
    (related : StateRel scalarRel view owners t s)
    (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (opened : FreshEntryCall owners s call) (bound : OwnersBelow owners s.nextTag)
    (pointer : PointerCell view t s cell loc old)
    (publicValue : PublicAt scalarRel t.heap s.heap loc)
    (argFT argFS argGT argGS : Source.Result) :
    ∃ tag t' s', tag = [old, s.nextTag] ∧
      Source.Steps (Head programT) 4 (retagThen cell call (beforeF cell call argFT argGT true))
        t (beforeF cell call argFT argGT true) t' ∧
      Source.Steps (Head programS) 4 (retagThen cell call (beforeF cell call argFS argGS false))
        s (beforeF cell call argFS argGS false) s' ∧
      OpenCall.FramedState scalarRel view (ownCall owners call [(tag, loc)])
        call tag cell.location loc (.reserved false) t' s' ∧
      Source.StateWF t' ∧ LocalCleanup t' s' loc cell.location cell.tag ∧
      OwnersBelow (ownCall owners call [(tag, loc)]) s'.nextTag ∧
      PublicAt scalarRel t'.heap s'.heap loc ∧
      RetagReplay t t' loc old s.nextTag call ∧ RetagReplay s s' loc old s.nextTag call ∧
      Outside loc.1 cell.location.1 t t' ∧ Outside loc.1 cell.location.1 s s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.retag_setup_reserved_with_aliases
    related wfT wfS rootT rootS opened bound pointer publicValue argFT argFS argGT argGS

/-- For a singleton incoming referent root, prove the literal local copy,
function-entry retag, pointer writeback and let on both sides. The resulting
Reserved frame supplies the input of `OpenCall.resume_f_then_g`, together
with the surviving local cells, the exact new call payload and the related
public scalar. -/
theorem retag_setup_reserved {programT programS : OpenCall.Program} {scalarRel : OpenCall.ScalarRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State} {loc : Location}
    {old : Sparse.NumericTag} {cell : Sparse.Place} {call : CallId}
    (related : StateRel scalarRel view owners t s)
    (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (opened : FreshEntryCall owners s call) (bound : OwnersBelow owners s.nextTag)
    (pointer : PointerCell view t s cell loc old)
    (publicValue : PublicAt scalarRel t.heap s.heap loc)
    (argFT argFS argGT argGS : Source.Result) :
    ∃ tag t' s', tag = [old, s.nextTag] ∧
      Source.Steps (Head programT) 4 (retagThen cell call (beforeF cell call argFT argGT true))
        t (beforeF cell call argFT argGT true) t' ∧
      Source.Steps (Head programS) 4 (retagThen cell call (beforeF cell call argFS argGS false))
        s (beforeF cell call argFS argGS false) s' ∧
      OpenCall.FramedState scalarRel view (ownCall owners call [(tag, loc)])
        call tag cell.location loc (.reserved false) t' s' ∧
      Source.StateWF t' ∧ LocalCleanup t' s' loc cell.location cell.tag ∧
      OwnersBelow (ownCall owners call [(tag, loc)]) s'.nextTag ∧
      PublicAt scalarRel t'.heap s'.heap loc ∧
      Activation.Site cell loc old s.nextTag call t' s' ∧
      Outside loc.1 cell.location.1 t t' ∧ Outside loc.1 cell.location.1 s s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.retag_setup_reserved
    related wfT wfS rootT rootS opened bound pointer publicValue argFT argFS argGT argGS

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
