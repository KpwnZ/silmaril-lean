module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.AfterG.Defs

/-!
# The paired activation in frozen PLDI 2025 Example 18

The optimized target writes 0 and the source writes 10 after `f`. Each
expression copies the local pointer, dereferences it and writes one scalar.
See `mutable_reorder_write_up_activated_paper.v:99–110` in the pinned artifact.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation

open OpenCall (LeafStep Program)

/-- The same no-fork leaf covers calls, local pointer loads and the checked
post-call suffix. -/
@[expose] def Step (program : Program) : LeafStep :=
  fun s e next s' => OpenCall.leaf program s e next s' ∨ AfterGStep s e next s'

@[expose] def rootInfo (root : Sparse.NumericTag) : Sparse.ItemInfo :=
  ⟨root, [], none, .disabled⟩

@[expose] def retagInfo (root via : Sparse.NumericTag) (call : CallId) : Sparse.ItemInfo :=
  ⟨via, [root], some ⟨call, .strong⟩, .reserved false⟩

abbrev rootItem (root : Sparse.NumericTag) (entries : Sparse.Entries) : Sparse.Item :=
  ⟨rootInfo root, entries⟩

abbrev retagItem (root via : Sparse.NumericTag) (call : CallId)
    (entries : Sparse.Entries) : Sparse.Item :=
  ⟨retagInfo root via call, entries⟩

/-- The allocation contains its root and the mutable function-entry retag.
Entries at every offset are supplied by the operational state. -/
@[expose] def RetagAllocation (s : Sparse.State) (loc : Location)
    (root via : Sparse.NumericTag) (call : CallId) : Prop :=
  ∃ rootEntries retagEntries, s.blocks loc.1 =
    some [⟨rootInfo root, rootEntries⟩, ⟨retagInfo root via call, retagEntries⟩]

/-- Physical preconditions for the restricted allocation shape. The caller
frame supplies the initialized Reserved witness and the singleton token. -/
structure Site (cell : Sparse.Place) (loc : Location) (root via : Sparse.NumericTag)
    (call : CallId) (target source : Sparse.State) : Prop where
  size : cell.size = 1
  cleanup : LocalCleanup target source loc cell.location cell.tag
  allocated : (source.heap loc).isSome = true
  targetTree : RetagAllocation target loc root via call
  sourceTree : RetagAllocation source loc root via call

/-- The pure view adds the unique Active heaplet at the written byte. Its
singleton ensuring-access token stays in the call map. -/
@[expose] def activeView (view : HeapletView) (tag : Tag) (loc : Location) : HeapletView :=
  { view with uniqueActiveAt := fun t l => (t = tag ∧ l = loc) ∨ view.uniqueActiveAt t l }

@[expose] def activateItem (via : Sparse.NumericTag) (off : Int) (item : Sparse.Item) : Sparse.Item :=
  if item.info.tag = via then
    { item with entries := fun k => if k = off then some ⟨.initialized, .active⟩ else item.entries k }
  else item

/-- The concrete activation successor. The write computation proves that
in the restricted allocation the root entry stays literally the same. -/
@[expose] def activatedState (s : Sparse.State) (loc : Location) (via : Sparse.NumericTag)
    (value : Int) : Sparse.State :=
  { OpenCall.overwrite s loc (.integer value) with
    blocks := fun b => if b = loc.1 then (s.blocks b).map (List.map (activateItem via loc.2))
      else s.blocks b }

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation
