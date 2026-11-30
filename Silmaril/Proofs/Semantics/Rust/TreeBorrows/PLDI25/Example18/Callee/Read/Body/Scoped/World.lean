module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Facts
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scope

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read (AccessEffect)
open Example18.Callee.Read.Scoped
open Entry (ownCall initCall)
open Entry.Scheduled.Read (PublicRead)
open OpenCall (Program ScalarRel overwrite)

theorem open_focus_core {programT programS : Program} {writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {parent : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State}
    (world : Callee.World writes rel view owners parent tag cell loc phase t s)
    (wfT : Source.StateWF t) (framesT framesS : List Source.Frame) :
    Entry.Scheduled.Step programT t (Source.fill framesT .initCall)
      (asThread (Source.fill framesT (.val [.callId s.nextCall]))) (initCall t) ∧
    (∀ {next after}, Entry.Scheduled.Step programT t (Source.fill framesT .initCall) next after →
      next = asThread (Source.fill framesT (.val [.callId s.nextCall])) ∧ after = initCall t) ∧
    Entry.Scheduled.Step programS s (Source.fill framesS .initCall)
      (asThread (Source.fill framesS (.val [.callId s.nextCall]))) (initCall s) ∧
    OpenWorld writes rel view owners parent s.nextCall tag cell loc phase (initCall t) (initCall s) ∧
    parent ≠ s.nextCall ∧ Source.StateWF (initCall t) := by
  obtain ⟨stepT, stepS, opened, fresh, apart, _, wfAfter⟩ := Body.explicit_child_open_core world wfT framesT framesS
  have absent : owners s.nextCall = none := by
    cases lookup : owners s.nextCall with
    | none => rfl
    | some payload =>
      have related := world.framed.related
      have liveS : s.nextCall ∈ s.calls := related.calls.symm ▸ related.live _ _ lookup
      exact (Nat.lt_irrefl _ (world.framed.wf.metadata.callsFresh _ liveS)).elim
  have noT : Entry.NoProtector (initCall t) s.nextCall := by
    rw [world.framed.related.nextCall]
    exact Entry.next_call_no_protector wfT
  refine ⟨stepT, ?_, stepS, ⟨opened, ⟨absent, noT, fresh.fresh⟩⟩, apart, wfAfter⟩
  rintro next after ⟨out, actual, rfl⟩
  have plan : Source.PrimStep (Entry.Allocation.Head programT) (Source.fill framesT .initCall)
      t (Source.fill framesT (.val [.callId t.nextCall])) (initCall t) [] :=
    ⟨framesT, _, _, rfl, rfl, .entry (.initCallIS t)⟩
  obtain ⟨outEq, stateEq⟩ := Prod.mk.inj (Entry.Scheduled.primitive_unique plan actual)
  exact ⟨congrArg asThread (outEq.symm.trans (by rw [world.framed.related.nextCall])), stateEq.symm⟩

theorem open_focus {programT programS : Program} {writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {parent : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State}
    (world : Callee.World writes rel view owners parent tag cell loc phase t s)
    (wfT : Source.StateWF t) (_bound : Entry.OwnersBelow owners s.nextTag) (framesT framesS : List Source.Frame) :
    Entry.Scheduled.Step programT t (Source.fill framesT .initCall)
      (asThread (Source.fill framesT (.val [.callId s.nextCall]))) (initCall t) ∧
    (∀ {next after}, Entry.Scheduled.Step programT t (Source.fill framesT .initCall) next after →
      next = asThread (Source.fill framesT (.val [.callId s.nextCall])) ∧ after = initCall t) ∧
    Entry.Scheduled.Step programS s (Source.fill framesS .initCall)
      (asThread (Source.fill framesS (.val [.callId s.nextCall]))) (initCall s) ∧
    OpenWorld writes rel view owners parent s.nextCall tag cell loc phase (initCall t) (initCall s) ∧
    parent ≠ s.nextCall := by
  obtain ⟨target, unique, source, held, different, _⟩ := open_focus_core world wfT framesT framesS
  exact ⟨target, unique, source, held, different⟩

theorem open_read {view : HeapletView} {owners : CallMap} {loc : Location} {t s : Sparse.State}
    {p : Sparse.Place} (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (site : PublicRead view owners loc t s p) :
    PublicRead view (ownCall owners s.nextCall []) loc (initCall t) (initCall s) p := by
  let store := site.store
  obtain ⟨_, atT, fixedT⟩ := store.treeT
  obtain ⟨_, atS, fixedS⟩ := store.treeS
  exact ⟨⟨store.size, store.outside, fun h => store.writable (heap_private h),
    store.allocatedT, store.allocatedS, ⟨_, atT, (Entry.write_after_init wfT atT).trans fixedT⟩,
    ⟨_, atS, (Entry.write_after_init wfS atS).trans fixedS⟩⟩, site.separate⟩

theorem close_read {view : HeapletView} {owners : CallMap} {child : CallId} {loc : Location}
    {t s : Sparse.State} {p : Sparse.Place} (empty : EmptyChild owners child t s)
    (site : PublicRead view (ownCall owners child []) loc t s p) :
    PublicRead view owners loc (closed t child) (closed s child) p := by
  let store := site.store
  obtain ⟨_, atT, fixedT⟩ := store.treeT
  obtain ⟨_, atS, fixedS⟩ := store.treeS
  have visible : ¬ view.privateAt owners p.location := by
    rintro (localAt | ⟨c, tag, payload, active, token, mem⟩)
    · exact store.writable (.inl localAt)
    · have ne : c ≠ child := by rintro rfl; simp [empty.outside] at token
      exact store.writable (.inr ⟨c, tag, payload, active, by simpa [ownCall, ne] using token, mem⟩)
  exact ⟨⟨store.size, store.outside, visible, store.allocatedT, store.allocatedS,
    ⟨_, atT, (write_closed empty.target atT).trans fixedT⟩,
    ⟨_, atS, (write_closed empty.source atS).trans fixedS⟩⟩, site.separate⟩

theorem overwrite_world {writes : Sparse.Place → Prop} {rel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {parent child : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State}
    {p : Sparse.Place} {v w : Sparse.Scalar}
    (held : OpenWorld writes rel view owners parent child tag cell loc phase t s)
    (site : Callee.PublicStore view (ownCall owners child []) loc t s p) (values : rel v w) :
    OpenWorld writes rel view owners parent child tag cell loc phase
      (overwrite t p.location v) (overwrite s p.location w) := by
  obtain ⟨_, oldT⟩ := Option.isSome_iff_exists.mp site.allocatedT
  obtain ⟨_, oldS⟩ := Option.isSome_iff_exists.mp site.allocatedS
  obtain ⟨_, treeT, fixedT⟩ := site.treeT
  obtain ⟨_, treeS, fixedS⟩ := site.treeS
  obtain ⟨_, _, framed, kept⟩ := OpenCall.public_head_match
    (targetProgram := fun _ => none) (sourceProgram := fun _ => none)
    (.write site.size site.outside site.writable oldT oldS treeT treeS fixedT fixedS values) held.world.framed
  refine ⟨⟨framed, ?_⟩, ⟨held.empty.outside, held.empty.target, held.empty.source⟩⟩
  intro q hq
  let before := held.world.writes q hq
  exact { before with allocatedT := (kept.targetDomain q.location).trans before.allocatedT
                      allocatedS := (kept.sourceDomain q.location).trans before.allocatedS }

theorem effect_world {writes : Sparse.Place → Prop} {rel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {parent child : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s t' s' : Sparse.State}
    (held : OpenWorld writes rel view owners parent child tag cell loc phase t s)
    (effect : AccessEffect writes rel t s t' s') :
    OpenWorld writes rel view owners parent child tag cell loc phase t' s' := by
  cases effect with
  | pure => exact held
  | store allowed values => exact overwrite_world held (held.world.writes _ allowed) values

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped
