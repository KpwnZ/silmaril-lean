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

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation
