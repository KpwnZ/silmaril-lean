module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.World
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Facts

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped.Protected
open PhaseScheduler (Model)
open Entry (ownCall retagRoot reservedChild newChild)

theorem open_child {m : Model} {loc : Location} {old : Sparse.NumericTag} {root : Sparse.Item}
    {t s : Sparse.State} (world : Parent m t s) (wfT : Source.StateWF t) (site : Site m loc old root t s)
    (framesT framesS : List Source.Frame) :
    let child := s.nextCall
    let t' := Entry.initCall t
    let s' := Entry.initCall s
    Entry.Scheduled.Step m.targetProgram t (Source.fill framesT .initCall)
      (asThread (Source.fill framesT (.val [.callId child]))) t' ∧
    (∀ {next after}, Entry.Scheduled.Step m.targetProgram t (Source.fill framesT .initCall) next after →
      next = asThread (Source.fill framesT (.val [.callId child])) ∧ after = t') ∧
    Entry.Scheduled.Step m.sourceProgram s (Source.fill framesS .initCall)
      (asThread (Source.fill framesS (.val [.callId child]))) s' ∧
    Empty m child t' s' ∧ Source.StateWF t' ∧ Site m loc old root t' s' ∧ m.call ≠ child := by
  obtain ⟨target, unique, source, empty, distinct, wf⟩ :=
    Scoped.open_focus_core (programT := m.targetProgram) (programS := m.sourceProgram) world wfT framesT framesS
  exact ⟨target, unique, source, empty, wf,
    ⟨site.referent, site.cell, site.publicByte, site.allocated, site.target, site.source, site.tag, site.otherStores⟩,
    distinct⟩

theorem lift_private {view : HeapletView} {owners : CallMap} {child : CallId} {l : Location}
    {payload : List (Tag × Location)} (absent : owners child = none) (h : view.privateAt owners l) :
    view.privateAt (ownCall owners child payload) l := by
  rcases h with loc | ⟨c, path, oldPayload, active, token, mem⟩
  · exact .inl loc
  · have ne : c ≠ child := by rintro rfl; rw [absent] at token; cases token
    exact .inr ⟨c, path, oldPayload, active, by simpa [ownCall, ne] using token, mem⟩

theorem private_or_site {view : HeapletView} {owners : CallMap} {child : CallId} {l loc : Location}
    {path : Tag} (h : view.privateAt (ownCall owners child [(path, loc)]) l) :
    view.privateAt owners l ∨ l = loc := by
  rcases h with localAt | ⟨c, tag, payload, active, token, mem⟩
  · exact .inl (.inl localAt)
  · by_cases eq : c = child
    · have same : [(path, loc)] = payload := by simpa [ownCall, eq] using token
      subst payload
      exact .inr (congrArg Prod.snd (List.mem_singleton.mp mem))
    · exact .inl (.inr ⟨c, tag, payload, active, by simpa [ownCall, eq] using token, mem⟩)

private theorem bound_empty {owners : CallMap} {child : CallId} {n : Nat}
    (bound : Entry.OwnersBelow owners n) : Entry.OwnersBelow (ownCall owners child []) n := by
  intro c payload path loc token mem
  by_cases eq : c = child
  · have same : [] = payload := by simpa [ownCall, eq] using token
    subst payload
    cases mem
  · exact bound c payload path loc (by simpa [ownCall, eq] using token) mem

private theorem parent_distinct {m : Model} {child : CallId} {t s : Sparse.State} (held : Empty m child t s) :
    m.call ≠ child := by
  intro eq
  have old := held.world.framed.frame.token
  simp [ownCall, eq] at old

theorem acquire {m : Model} {loc : Location} {old : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State}
    (held : Empty m child t s) (wfT : Source.StateWF t)
    (site : Site m loc old root t s) (bound : Entry.OwnersBelow m.owners s.nextTag)
    (framesT framesS : List Source.Frame) :
    Acquires m loc old child root t s framesT framesS := by
  let t' := retagRoot t loc old child root
  let s' := retagRoot s loc old child root
  have oldRel := held.world.framed.related
  have fresh : Entry.FreshEntryCall (ownCall m.owners child []) s child :=
    ⟨by simp [ownCall], held.empty.source⟩
  obtain ⟨runT, runS, linked, wfT', wfS', footT, footS, path, clear, rootAt⟩ :=
    Entry.retag_common_root oldRel wfT held.world.framed.wf site.target site.source
      site.tag site.allocated fresh held.empty.target (bound_empty bound)
  have ownersEq : ownCall (ownCall m.owners child []) child [([old, s.nextTag], loc)] =
      ChildOwners m loc old s.nextTag child := by
    funext c
    by_cases here : c = child <;> simp [ownCall, here, ChildOwners]
  rw [ownersEq] at linked
  have target : t'.blocks loc.1 = some (childTree root loc old s.nextTag child) := by
    simp [t', retagRoot, childTree, replaceBlock, ← oldRel.nextTag]
  have source : s'.blocks loc.1 = some (childTree root loc old s.nextTag child) := by
    simp [s', retagRoot, childTree, replaceBlock]
  have outside {x : Sparse.State} {b : Block} (ne : b ≠ loc.1) :
      (retagRoot x loc old child root).blocks b = x.blocks b := by simp [retagRoot, replaceBlock, ne]
  have distinct := parent_distinct held
  have rootOrChild {tree : Sparse.Tree} {item : Sparse.Item}
      (h : some (childTree root loc old s.nextTag child) = some tree) (mem : item ∈ tree) :
      item.info.protector.map Protector.call ≠ some m.call := by
    cases Option.some.inj h
    simp only [childTree, List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl
    · simp [clear]
    · simpa [reservedChild, newChild, retagProtector] using distinct.symm
  let before := held.world.framed.frame
  have frame : OpenCall.Frame m.view (ChildOwners m loc old s.nextTag child) m.call m.tag m.cell.location
      m.loc (.reserved false) t' s' := by
    refine { before with token := ?_, protectedEntry := ?_, footprint := ?_ }
    · simpa [ChildOwners, ownCall, distinct] using before.token
    · obtain ⟨tree, item, lookup, member, tag, prot, entry⟩ := before.protectedEntry
      exact ⟨tree, item, (outside site.referent.symm).trans lookup, member, tag, prot, entry⟩
    · intro b tree lookup item member off protector initialized
      by_cases same : b = loc.1
      · subst b
        exact (rootOrChild (source.symm.trans lookup) member protector).elim
      · exact before.footprint b tree ((outside same).symm.trans lookup) item member off protector initialized
  have writes : ∀ p, m.allowed p → Callee.PublicStore m.view (ChildOwners m loc old s.nextTag child) m.loc t' s' p := by
    intro p hp
    let previous := held.world.writes p hp
    obtain ⟨_, atT, fixedT⟩ := previous.treeT
    obtain ⟨_, atS, fixedS⟩ := previous.treeS
    have other := site.otherStores p hp
    refine ⟨previous.size, previous.outside, ?_, previous.allocatedT, previous.allocatedS,
      ⟨_, (outside other).trans atT, fixedT⟩, ⟨_, (outside other).trans atS, fixedS⟩⟩
    intro privateNow
    rcases private_or_site privateNow with old | here
    · exact previous.writable (lift_private held.empty.outside old)
    · exact other (congrArg Prod.fst here)
  have pub : PublicAt m.scalarRel t'.heap s'.heap loc := by
    have allocatedT : (t.heap loc).isSome = true := oldRel.heapDomain loc ▸ site.allocated
    rcases oldRel.heap loc allocatedT with relatedValue | privateOld
    · exact relatedValue
    · exact (site.publicByte (Scoped.heap_private privateOld)).elim
  have live : Live m loc old s.nextTag child root t' s' :=
    ⟨⟨⟨linked, wfS', frame⟩, writes⟩, wfT', held.empty.outside, distinct, target, source, path, clear, rootAt,
      fun b tree other atB => held.empty.target b tree ((outside other).symm.trans atB),
      fun b tree other atB => held.empty.source b tree ((outside other).symm.trans atB),
      footT, footS, pub, site.otherStores⟩
  have planT : Source.PrimStep (Entry.Allocation.Head m.targetProgram) (redex loc old child)
      t (.val [.pointer loc s.nextTag]) t' [] := by
    rw [oldRel.nextTag]
    exact ⟨[], _, _, rfl, rfl, .entry (.retagIS runT)⟩
  have planS : Source.PrimStep (Entry.Allocation.Head m.sourceProgram) (redex loc old child)
      s (.val [.pointer loc s.nextTag]) s' [] := ⟨[], _, _, rfl, rfl, .entry (.retagIS runS)⟩
  obtain ⟨edgeT, unique⟩ := Scoped.checked framesT planT
  exact ⟨edgeT, unique, (Scoped.checked framesS planS).1, live⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected
