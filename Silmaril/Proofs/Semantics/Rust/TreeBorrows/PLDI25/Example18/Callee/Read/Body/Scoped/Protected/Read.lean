module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Facts
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Open

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected
open Entry (ownCall retagRoot)
open Entry.Scheduled.Read (PublicRead)
open PhaseScheduler (Model)

theorem retag_read {m : Model} {loc : Location} {old : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State} {p : Sparse.Place}
    (held : Empty m child t s) (other : p.location.1 ≠ loc.1)
    (before : PublicRead m.view (ownCall m.owners child []) m.loc t s p) :
    PublicRead m.view (ChildOwners m loc old s.nextTag child) m.loc
      (retagRoot t loc old child root) (retagRoot s loc old child root) p := by
  let store := before.store
  obtain ⟨_, atT, fixedT⟩ := store.treeT
  obtain ⟨_, atS, fixedS⟩ := store.treeS
  refine ⟨⟨store.size, store.outside, ?_, store.allocatedT, store.allocatedS, ⟨_, ?_, fixedT⟩,
    ⟨_, ?_, fixedS⟩⟩, before.separate⟩
  · intro h
    rcases private_or_site h with oldPrivate | atChild
    · exact store.writable (lift_private held.empty.outside oldPrivate)
    · exact other (congrArg Prod.fst atChild)
  · simpa [retagRoot, replaceBlock, other] using atT
  · simpa [retagRoot, replaceBlock, other] using atS

theorem close_read {m : Model} {loc : Location} {old via : Sparse.NumericTag}
    {child : CallId} {root : Sparse.Item} {t s : Sparse.State} {p : Sparse.Place}
    (held : Live m loc old via child root t s) (other : p.location.1 ≠ loc.1)
    (before : PublicRead m.view (ChildOwners m loc old via child) m.loc t s p) :
    PublicRead m.view m.owners m.loc (closed t child) (closed s child) p := by
  let store := before.store
  obtain ⟨_, atT, fixedT⟩ := store.treeT
  obtain ⟨_, atS, fixedS⟩ := store.treeS
  exact ⟨⟨store.size, store.outside, fun h => store.writable (lift_private held.outside h),
    store.allocatedT, store.allocatedS,
    ⟨_, atT, (Scoped.write_filter_call (held.targetOther _ _ other atT)).trans fixedT⟩,
    ⟨_, atS, (Scoped.write_filter_call (held.sourceOther _ _ other atS)).trans fixedS⟩⟩, before.separate⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected
