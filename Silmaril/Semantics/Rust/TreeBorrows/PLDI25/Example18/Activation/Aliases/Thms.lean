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

/-- Exact inversion and construction of the literal source store in the full activation runtime. -/
theorem literal_store_step_iff {program : Program} {s s' : Sparse.State} {loc : Location}
    {via : Sparse.NumericTag} {v : Int} {rest : Source.Expr} {next : Thread} :
    Step program s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest) next s' ↔
    next = .inl (seq (.val [.poison]) rest) ∧ (s.heap loc).isSome = true ∧
    ∃ old new, s.blocks loc.1 = some old ∧ ProtectedWrite.write old s.calls ⟨loc, via, 1⟩ = some new ∧
      s' = {OpenCall.overwrite s loc (.integer v) with blocks := replaceBlock s.blocks loc.1 new} :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.literal_store_step_iff

/-- At the literal integer store, progress is equivalent to allocation and a successful sparse write. -/
theorem literal_store_reducible_iff {program : Program} {s : Sparse.State} {loc : Location}
    {via : Sparse.NumericTag} {v : Int} {rest : Source.Expr} :
    Concurrent.Reducible (Step program) s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest) ↔
    (s.heap loc).isSome = true ∧ ∃ old new, s.blocks loc.1 = some old ∧
      ProtectedWrite.write old s.calls ⟨loc, via, 1⟩ = some new :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.literal_store_reducible_iff

/-- Every step at the literal integer store has the same continuation and state. -/
theorem literal_store_deterministic {program : Program} {s s₁ s₂ : Sparse.State} {loc : Location}
    {via : Sparse.NumericTag} {v : Int} {rest : Source.Expr} {next₁ next₂ : Thread}
    (first : Step program s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest) next₁ s₁)
    (second : Step program s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer v])) rest) next₂ s₂) :
    next₁ = next₂ ∧ s₁ = s₂ :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.literal_store_deterministic
    first second

/-- Schedule just the selected source slot for the literal copy and dereference. Pool safety
then supplies the store and excludes any live initialized foreign item at the written byte. -/
theorem source_store_of_safe {program : Program} {scalarRel : ScalarRel} {view : HeapletView}
    {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag} {cell : Sparse.Place}
    {loc : Location} {t : Sparse.State} {source : Pool} {i : Nat}
    (argG : Source.Result)
    (atAfterF : source.threads[i]? = some (asThread (OpenCall.afterF cell call argG false)))
    (safe : Concurrent.PoolSafe (Step program) source)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false)
      t source.state)
    (size : cell.size = 1) (cleanup : LocalCleanup t source.state loc cell.location cell.tag) :
    let rest := seq (OpenCall.callExpr "g" argG) (OpenCall.afterG cell call false)
    let redex := seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 10])) rest
    Concurrent.PoolSteps (Step program) source [i, i] (source.replace i (.inl redex) source.state) ∧
    (source.state.heap loc).isSome = true ∧
    ∃ old new, source.state.blocks loc.1 = some old ∧
      ProtectedWrite.write old source.state.calls ⟨loc, via, 1⟩ = some new ∧
      ∀ {writer cousin}, old.find? (fun item => item.info.tag == via) = some writer →
        cousin ∈ old → (accessRelation cousin.info.path writer.info.path).isLocal = false →
        (cousin.effective loc.2).init = .lazy ∨ protectorActive source.state.calls cousin.info.protector = false :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.source_store_of_safe
    argG atAfterF safe framed size cleanup

/-- Compute the sparse activation update once the foreign blockers have been ruled out.
The write materializes the covered entry and keeps interior-mutable Reserved. -/
theorem cousin_write {s : Sparse.State} {loc : Location} {root via : Sparse.NumericTag}
    {call : CallId} {re we : Sparse.Entries} {tail : Sparse.Tree}
    (wf : Source.StateWF s) (tree : s.blocks loc.1 = some (rootItem root re :: retagItem root via call we :: tail))
    (r : re loc.2 = some ⟨.initialized, .active⟩) (w : we loc.2 = some ⟨.initialized, .reserved false⟩)
    (cousins : ∀ i ∈ tail, accessRelation i.info.path [root, via] = .cousin)
    (clear : ∀ i ∈ tail, (i.effective loc.2).init = .lazy ∨ protectorActive s.calls i.info.protector = false) :
    ProtectedWrite.write (rootItem root re :: retagItem root via call we :: tail) s.calls ⟨loc, via, 1⟩ =
      some ((rootItem root re :: retagItem root via call we :: tail).map (activateCousinItem root via loc.2)) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.cousin_write
    wf tree r w cousins clear

/-- From a reachable source pool at the literal post-`f` continuation, derive the actual source
write from ordinary `PoolSafe` and replay it on the target. The four-step traces reach `g`
with the Active state relation and exact runtime footprint. -/
theorem activate_after_f_of_safe {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t : Sparse.State} {initial source : Pool} {history : List Nat} {i : Nat}
    (argGT argGS : Source.Result)
    (atAfterF : source.threads[i]? = some (asThread (OpenCall.afterF cell call argGS false)))
    (safe : Concurrent.PoolSafe (Step programS) initial)
    (reached : Concurrent.PoolSteps (Step programS) initial history source)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc
      (.reserved false) t source.state)
    (wfT : Source.StateWF t)
    (size : cell.size = 1) (cleanup : LocalCleanup t source.state loc cell.location cell.tag)
    (targetTree : CousinAllocation t loc root via call) (sourceTree : CousinAllocation source.state loc root via call) :
    let t' := activatedCousinState t loc root via 0
    let s' := activatedCousinState source.state loc root via 10
    let atGT := .inl (seq (OpenCall.callExpr "g" argGT) (OpenCall.afterG cell call true))
    let atGS := .inl (seq (OpenCall.callExpr "g" argGS) (OpenCall.afterG cell call false))
    Concurrent.LocalSteps (Step programT) 4 (asThread (OpenCall.afterF cell call argGT true)) t atGT t' ∧
    Concurrent.PoolSteps (Step programS) source [i, i, i, i] (source.replace i atGS s') ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active t' s' ∧
    Source.StateWF t' ∧ ProtectedScalar (activeView view [root, via] loc) owners s' call [root, via] loc ∧
    LocalCleanup t' s' loc cell.location cell.tag ∧ t'.heap loc = some (.integer 0) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.activate_after_f_of_safe
    argGT argGS atAfterF safe reached framed wfT size cleanup targetTree sourceTree

/-- Invert the actual source store and replay its borrow effect on the target. The source
successor is fixed and both stores establish the Active frame. -/
theorem cousin_store_of_step {programT programS : Program} {scalarRel : ScalarRel}
    {view : HeapletView} {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s s' : Sparse.State} {nextS : Thread} (restT restS : Source.Expr)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (wfT : Source.StateWF t)
    (cleanup : LocalCleanup t s loc cell.location cell.tag)
    (targetTree : CousinAllocation t loc root via call) (sourceTree : CousinAllocation s loc root via call)
    (stepS : Step programS s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 10])) restS) nextS s') :
    let t' := activatedCousinState t loc root via 0
    let expectedS := activatedCousinState s loc root via 10
    nextS = .inl (seq (.val [.poison]) restS) ∧ s' = expectedS ∧
    Step programT t (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 0])) restT)
      (.inl (seq (.val [.poison]) restT)) t' ∧
    FramedState scalarRel (activeView view [root, via] loc) owners call [root, via] cell.location loc .active
      (activatedCousinState t loc root via 0) (activatedCousinState s loc root via 10) ∧
    Source.StateWF (activatedCousinState t loc root via 0) ∧
    ProtectedScalar (activeView view [root, via] loc) owners (activatedCousinState s loc root via 10) call [root, via] loc ∧
    LocalCleanup (activatedCousinState t loc root via 0) (activatedCousinState s loc root via 10)
      loc cell.location cell.tag ∧
    (activatedCousinState t loc root via 0).heap loc = some (.integer 0) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.cousin_store_of_step
    restT restS framed wfT cleanup targetTree sourceTree stepS

/-- The literal copy and dereference steps expose the two store redexes without changing state. -/
theorem cousin_load_steps {programT programS : Program} {scalarRel : ScalarRel} {view : HeapletView}
    {owners : CallMap} {call : CallId} {root via : Sparse.NumericTag}
    {cell : Sparse.Place} {loc : Location} {t s : Sparse.State} (restT restS : Source.Expr)
    (framed : FramedState scalarRel view owners call [root, via] cell.location loc (.reserved false) t s)
    (size : cell.size = 1) (cleanup : LocalCleanup t s loc cell.location cell.tag) :
    let pointer : Source.Expr := .val [.pointer loc via]
    let afterCopyT := seq (.write (.deref pointer 1) (.val [.integer 0])) restT
    let afterCopyS := seq (.write (.deref pointer 1) (.val [.integer 10])) restS
    Step programT t (seq (.write (.deref (.copy (.place cell)) 1) (.val [.integer 0])) restT) (.inl afterCopyT) t ∧
    Step programS s (seq (.write (.deref (.copy (.place cell)) 1) (.val [.integer 10])) restS) (.inl afterCopyS) s ∧
    Step programT t afterCopyT (.inl (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 0])) restT)) t ∧
    Step programS s afterCopyS (.inl (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer 10])) restS)) s :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.cousin_load_steps
    restT restS framed size cleanup

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation
