module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Facts

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped
open Entry (ownCall NoProtector)
open Entry.Scheduled (Step Head)
open OpenCall (Program ScalarRel)
open ProtectorEnd

theorem close_focus_with {program : Program} {s : Sparse.State} {child : CallId}
    {plan : EndPlan} {blocks : Sparse.Blocks} (live : child ∈ s.calls)
    (covers : plan.Covers s.blocks child) (access : accessAll s.blocks s.calls child plan = some blocks)
    (frames : List Source.Frame) :
    Step program s (Source.fill frames (.endCall (.val [.callId child])))
      (asThread (Source.fill frames (.val [.poison]))) { closed s child with blocks } ∧
    ∀ {next after}, Step program s (Source.fill frames (.endCall (.val [.callId child]))) next after →
      next = asThread (Source.fill frames (.val [.poison])) ∧ after = { closed s child with blocks } := by
  have planned : Head program (.endCall (.val [.callId child])) s (.val [.poison]) { closed s child with blocks } [] :=
    Or.inr (Or.inl (Or.inr (.headImpure (.endCallBS child)
      (.endCallIS live covers access))))
  refine ⟨⟨_, ⟨frames, _, _, rfl, rfl, planned⟩, rfl⟩, ?_⟩
  rintro next after ⟨_, ⟨context, a, b, input, rfl, rule⟩, rfl⟩
  obtain ⟨rfl, rfl⟩ := Entry.Scheduled.focus_unique planned rule input
  rcases rule with h | (h | h) | h
  · cases h with
    | entry force => cases force with
      | copyBind cb => cases cb
      | openCall op => cases op with
        | pure p => cases p
  · cases h with | headImpure e _ => cases e
  · cases h with
    | headImpure e bor =>
      cases e
      cases bor with
      | endCallIS _ cover run =>
        have eq := accessAll_eq_of_covers cover covers run access
        cases eq
        exact ⟨rfl, rfl⟩
  · cases h with | copyBind cb => cases cb

theorem close_focus {program : Program} {s : Sparse.State} {child : CallId}
    (empty : NoProtector s child) (live : child ∈ s.calls) (frames : List Source.Frame) :
    Step program s (Source.fill frames (.endCall (.val [.callId child])))
      (asThread (Source.fill frames (.val [.poison]))) (closed s child) ∧
    ∀ {next after}, Step program s (Source.fill frames (.endCall (.val [.callId child]))) next after →
      next = asThread (Source.fill frames (.val [.poison])) ∧ after = closed s child :=
  close_focus_with live (empty_cover empty) (empty_access s child) frames

private theorem drop_blocks {t s : Sparse.State} {child : CallId}
    (active : child ∈ s.calls) (calls : s.calls = t.calls) (empty : NoProtector s child)
    (rel : BlocksEqual s.calls s.blocks t.blocks) :
    BlocksEqual (closed s child).calls s.blocks t.blocks := by
  obtain ⟨blocksS, blocksT, _, _, related, outside⟩ :=
    endCall_match (writer := fun _ _ => none) active calls rel (empty_cover empty)
      (fun b tree lookup off => ⟨snapshot_empty (empty b tree lookup) off, by simp, by simp⟩)
  have left : blocksS = s.blocks := funext fun b => (outside b (by simp [emptyPlan])).1
  have right : blocksT = t.blocks := funext fun b => (outside b (by simp [emptyPlan])).2
  simpa only [closed, left, right] using related

private theorem parent_owner {owners : CallMap} {parent child : CallId} {payload : List (Tag × Location)}
    (parentToken : ownCall owners child [] parent = some payload)
    (nonempty : payload ≠ []) : owners parent = some payload := by
  by_cases same : parent = child
  · have eq : [] = payload := by simpa [ownCall, same] using parentToken
    exact (nonempty eq.symm).elim
  · simpa [ownCall, same] using parentToken

theorem close_world {writes : Sparse.Place → Prop} {rel : ScalarRel} {view : HeapletView}
    {owners : CallMap} {parent child : CallId} {tag : Tag} {cell loc : Location}
    {phase : Permission} {t s : Sparse.State}
    (before : OpenWorld writes rel view owners parent child tag cell loc phase t s) :
    child ∈ t.calls ∧ child ∈ s.calls ∧
    Callee.World writes rel view owners parent tag cell loc phase (closed t child) (closed s child) := by
  let world := before.world
  let empty := before.empty
  have activeT := world.framed.related.live child [] (by simp [ownCall])
  have activeS : child ∈ s.calls := world.framed.related.calls.symm ▸ activeT
  have oldOwner {c payload} (atC : owners c = some payload) : c ≠ child := by
    rintro rfl
    rw [empty.outside] at atC
    cases atC
  have liftOwner {c payload} (atC : owners c = some payload) :
      ownCall owners child [] c = some payload := by
    simpa [ownCall, oldOwner atC] using atC
  have state : StateRel rel view owners (closed t child) (closed s child) := by
    let related := world.framed.related
    refine ⟨related.heapDomain, drop_blocks (t := t) (s := s) activeS related.calls empty.source related.blocks,
      related.nextTag, related.nextCall, congrArg (List.filter (· != child)) related.calls, ?_, ?_, ?_⟩
    · intro l present
      exact (related.heap l present).imp id heap_private
    · intro c payload token
      exact List.mem_filter.mpr ⟨related.live c payload (liftOwner token), by simp [oldOwner token]⟩
    · intro c d p q a x y hc hd hmem dmem
      exact related.uniqueOwner c d p q a x y (liftOwner hc) (liftOwner hd) hmem dmem
  have frame : OpenCall.Frame view owners parent tag cell loc phase (closed t child) (closed s child) :=
    { world.framed.frame with token := parent_owner world.framed.frame.token (by simp) }
  refine ⟨activeT, activeS, ⟨⟨state, wf_closed empty.source world.framed.wf, frame⟩, ?_⟩⟩
  intro p hp
  let permit := world.writes p hp
  obtain ⟨_, atT, fixedT⟩ := permit.treeT
  obtain ⟨_, atS, fixedS⟩ := permit.treeS
  exact ⟨permit.size, permit.outside, fun h => permit.writable (by
      rcases h with localAt | ⟨c, tag, payload, active, token, mem⟩
      · exact .inl localAt
      · exact .inr ⟨c, tag, payload, active, liftOwner token, mem⟩),
    permit.allocatedT, permit.allocatedS,
    ⟨_, atT, (write_closed empty.target atT).trans fixedT⟩,
    ⟨_, atS, (write_closed empty.source atS).trans fixedS⟩⟩

theorem explicit_child_close {programT programS : Program} {writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {parent child : CallId} {tag : Tag}
    {cell loc : Location} {phase : Permission} {t s : Sparse.State}
    (world : OpenWorld writes rel view owners parent child tag cell loc phase t s)
    (framesT framesS : List Source.Frame) :
    Step programT t (Source.fill framesT (.endCall (.val [.callId child])))
      (asThread (Source.fill framesT (.val [.poison]))) (closed t child) ∧
    (∀ {next after}, Step programT t (Source.fill framesT (.endCall (.val [.callId child]))) next after →
      next = asThread (Source.fill framesT (.val [.poison])) ∧ after = closed t child) ∧
    Step programS s (Source.fill framesS (.endCall (.val [.callId child])))
      (asThread (Source.fill framesS (.val [.poison]))) (closed s child) ∧
    Callee.World writes rel view owners parent tag cell loc phase (closed t child) (closed s child) ∧
    (ownCall owners child []).erase child = owners ∧
    child ∉ (closed t child).calls ∧ child ∉ (closed s child).calls := by
  obtain ⟨liveT, liveS, frame⟩ := close_world world
  obtain ⟨stepT, unique⟩ := close_focus world.empty.target liveT framesT
  exact ⟨stepT, unique, (close_focus world.empty.source liveS framesS).1, frame,
    restored_owners world.empty.outside, by simp [closed], by simp [closed]⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped
