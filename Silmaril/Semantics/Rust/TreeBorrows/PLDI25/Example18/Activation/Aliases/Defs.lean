module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Trace.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation

/-- An explicit Disabled byte remains identical after a cousin write.
An initialized byte with an active protector is rejected by the write. -/
@[expose] def DisabledCousinAt (calls : List CallId) (tag : Tag) (off : Int)
    (item : Sparse.Item) : Prop :=
  accessRelation item.info.path tag = .cousin ∧
    ∃ init, item.entries off = some ⟨init, .disabled⟩ ∧
      (init = .lazy ∨ protectorActive calls item.info.protector = false)

/-- The root-first allocation after the function-entry retag, with old
descendants after that retag in the retained tree order. -/
@[expose] def AliasedRetagAllocation (s : Sparse.State) (loc : Location)
    (root via : Sparse.NumericTag) (call : CallId) : Prop :=
  ∃ rootEntries retagEntries aliases, s.blocks loc.1 =
    some (⟨rootInfo root, rootEntries⟩ :: ⟨retagInfo root via call, retagEntries⟩ :: aliases) ∧
    ∀ item ∈ aliases, DisabledCousinAt s.calls [root, via] loc.2 item

structure AliasedSite (cell : Sparse.Place) (loc : Location) (root via : Sparse.NumericTag)
    (call : CallId) (target source : Sparse.State) : Prop where
  size : cell.size = 1
  cleanup : LocalCleanup target source loc cell.location cell.tag
  allocated : (source.heap loc).isSome = true
  targetTree : AliasedRetagAllocation target loc root via call
  sourceTree : AliasedRetagAllocation source loc root via call

/-- Only the tree shape is fixed. Older descendants are cousins of the fresh
retag, with arbitrary byte permissions subject to the runtime invariants. -/
@[expose] def CousinAllocation (s : Sparse.State) (loc : Location)
    (root via : Sparse.NumericTag) (call : CallId) : Prop :=
  ∃ rootEntries retagEntries cousins, s.blocks loc.1 =
    some (rootItem root rootEntries :: retagItem root via call retagEntries :: cousins) ∧
    ∀ item ∈ cousins, accessRelation item.info.path [root, via] = .cousin

/-- The foreign result on a well-formed item after a successful write.
Interior-mutable Reserved has no protector in a well-formed tree. -/
@[expose] def cousinResult (old : LazyPermission) : LazyPermission :=
  ⟨old.init, if old.permission = .reservedIM then .reservedIM else .disabled⟩

/-- Update the retained ordered allocation. The root stays intact, the
writer becomes Active, and the cousins materialize their foreign-write results. -/
@[expose] def activateCousinItem (root via : Sparse.NumericTag) (off : Int) (item : Sparse.Item) : Sparse.Item :=
  if item.info.tag = root then item
  else if item.info.tag = via then activateItem via off item
  else { item with entries := fun k => if k = off then some (cousinResult (item.effective off)) else item.entries k }

/-- The state produced by the protected write on a root, fresh child, and
its cousins. Calls, counters and unrelated blocks are preserved. -/
@[expose] def activatedCousinState (s : Sparse.State) (loc : Location) (root via : Sparse.NumericTag)
    (value : Int) : Sparse.State :=
  { OpenCall.overwrite s loc (.integer value) with
    blocks := fun b => if b = loc.1 then (s.blocks b).map (List.map (activateCousinItem root via loc.2))
      else s.blocks b }

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation
