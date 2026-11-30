module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation

open OpenCall (Program ScalarRel FramedState seq)

/-- Foreign writes preserve initialization. A live protector rejects an initialized byte.
With no active protector, interior-mutable Reserved survives and other permissions become Disabled. -/
theorem foreign_write {rel : Relation} (foreign : rel.isLocal = false)
    (active : Bool) (old : LazyPermission) :
    applyAccessPerm .write rel active old =
      if active && old.init == .initialized then none else
        some ⟨old.init, if !active && old.permission == .reservedIM then .reservedIM else .disabled⟩ :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.foreign_write
    foreign active old

/-- A live initialized foreign item blocks the actual one-byte sparse write. -/
theorem write_blocked {tree : Sparse.Tree} {calls : List CallId} {loc : Location}
    {via : Sparse.NumericTag} {writer cousin : Sparse.Item}
    (found : tree.find? (fun item => item.info.tag == via) = some writer)
    (member : cousin ∈ tree) (foreign : (accessRelation cousin.info.path writer.info.path).isLocal = false)
    (initialized : (cousin.effective loc.2).init = .initialized)
    (live : protectorActive calls cousin.info.protector = true) :
    ProtectedWrite.write tree calls ⟨loc, via, 1⟩ = none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.write_blocked
    found member foreign initialized live

/-- The checked sparse write activates the fresh retag and retains every old Disabled cousin
with its exact entries and protector. -/
theorem aliased_write {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {re we : Sparse.Entries} {aliases : Sparse.Tree}
    (wf : Source.StateWF s) (tree : s.blocks loc.1 = some (rootItem root re :: retagItem root via call we :: aliases))
    (r : re loc.2 = some ⟨.initialized, .active⟩) (w : we loc.2 = some ⟨.initialized, .reserved false⟩)
    (safe : ∀ item ∈ aliases, DisabledCousinAt s.calls [root, via] loc.2 item) :
    ProtectedWrite.write (rootItem root re :: retagItem root via call we :: aliases) s.calls ⟨loc, via, 1⟩ =
      some (rootItem root re :: activateItem via loc.2 (retagItem root via call we) :: aliases) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.aliased_write
    wf tree r w safe

/-- Four literal steps on each side from the post-`f` continuations, with an Active related state,
private ownership, and the local cleanup facts. Use `trace_steps` to embed in `Activation.Step`. -/
theorem activate_after_f_with_aliases {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s : Sparse.State} (argGT argGS : Source.Result)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (wfT : Source.StateWF t) (site : AliasedSite cell loc root via call t s) :
    Concurrent.LocalSteps (TraceStep programT cell loc) 4 (asThread (OpenCall.afterF cell call argGT true)) t
      (.inl (seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true))) (activatedState t loc via 0) ∧
    Concurrent.LocalSteps (TraceStep programS cell loc) 4 (asThread (OpenCall.afterF cell call argGS false)) s
      (.inl (seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false))) (activatedState s loc via 10) ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedState t loc via 0) (activatedState s loc via 10) ∧
    Source.StateWF (activatedState t loc via 0) ∧
    ProtectedScalar (activeView view [root, via] loc) owners (activatedState s loc via 10) call [root, via] loc ∧
    LocalCleanup (activatedState t loc via 0) (activatedState s loc via 10) loc cell.location cell.tag ∧
    (activatedState t loc via 0).heap loc = some (.integer 0) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.activate_after_f_with_aliases
    argGT argGS framed wfT site

/-- If a live initialized foreign item is still present after `f`, the source copies and
dereferences the local pointer, then the literal store of 10 has no `Activation.Step`. -/
theorem source_after_f_blocked {program : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {via : Sparse.NumericTag}
    {root : Sparse.NumericTag} {cell : Sparse.Place} {loc : Location} {t s : Sparse.State}
    {tree : Sparse.Tree} {writer cousin : Sparse.Item} (argG : Source.Result)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc
      (.reserved false) t s)
    (size : cell.size = 1) (cleanup : LocalCleanup t s loc cell.location cell.tag)
    (treeAt : s.blocks loc.1 = some tree)
    (found : tree.find? (fun item => item.info.tag == via) = some writer)
    (member : cousin ∈ tree) (foreign : (accessRelation cousin.info.path writer.info.path).isLocal = false)
    (initialized : (cousin.effective loc.2).init = .initialized)
    (live : protectorActive s.calls cousin.info.protector = true) :
    let redex := seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 10]))
      (seq (OpenCall.callExpr "g" argG) (OpenCall.afterG cell call false))
    Concurrent.LocalSteps (Step program) 2 (asThread (OpenCall.afterF cell call argG false)) s
      (.inl redex) s ∧ (∀ next s', ¬ Step program s redex next s') :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.source_after_f_blocked
    argG framed size cleanup treeAt found member foreign initialized live

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation
