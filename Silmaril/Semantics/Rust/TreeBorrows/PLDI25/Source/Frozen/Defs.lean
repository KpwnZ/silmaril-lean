module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Defs

/-!
# Frozen PLDI 2025 Copy and Let constructors (Example 19)

Source paths refer to the Tree Borrows directory in the Zenodo ZIP pinned in
`PLDI25.Defs`. Blocks, offsets, tags, scalars, and expressions reuse the
encodings in `Sparse` and `Source`. Map operations are interpreted on lookup
graphs, so insertion changes precisely one key. The tree follows
`tree.v:tree`: the two links point to the next sibling and the first child.
The order of the flattened list is node, siblings, children, matching the
sequencing in `tree.v:join_nodes`.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen

structure Item where
  tag : Sparse.NumericTag
  protector : Option Protector
  defaultPerm : Permission
  entries : Sparse.Entries

inductive Tree where
  | empty
  | branch (item : Item) (sibling child : Tree)

@[expose] def Item.encode (item : Item) (ancestors : List Sparse.NumericTag) : Sparse.Item :=
  ⟨⟨item.tag, ancestors, item.protector, item.defaultPerm⟩, item.entries⟩

@[expose] def Tree.encode (ancestors : List Sparse.NumericTag) : Tree → Sparse.Tree
  | .empty => []
  | .branch item sibling child =>
    item.encode ancestors :: (sibling.encode ancestors ++ child.encode (ancestors ++ [item.tag]))

/-- `bor_semantics.v:tree_contains` via `tree.v:exists_node`. -/
@[expose] def Tree.contains (tag : Sparse.NumericTag) : Tree → Bool
  | .empty => false
  | .branch item sibling child =>
    item.tag == tag || sibling.contains tag || child.contains tag

/-- `bor_semantics.v:StrictParentChildIn` tests the child forest at every
branch with the parent tag. With a missing parent the test is vacuous. -/
@[expose] def Tree.strictParent (parent child : Sparse.NumericTag) : Tree → Bool
  | .empty => true
  | .branch item sibling children =>
    (!(item.tag == parent) || children.contains child) &&
      sibling.strictParent parent child && children.strictParent parent child

/-- `bor_semantics.v:rel_dec` returns Child exactly when the accessed tag is
the node itself or its descendant. Only Child versus Foreign enters the
read permission transition and its initialization/protector check. -/
@[expose] def Tree.localRead (tree : Tree) (via node : Sparse.NumericTag) : Bool :=
  via == node || tree.strictParent node via

@[expose] def insert {κ α : Type} [DecidableEq κ] (map : κ → Option α) (key : κ) (value : α) :
    κ → Option α :=
  fun k => if k = key then some value else map k

/-- `bor_semantics.v:mem_apply_loc, mem_apply_locs, mem_apply_range'`.
Read the current entry, insert the result, then advance the signed offset. -/
@[expose] def memApplyLocs {α : Type} (f : Option α → Option α) (off : Int) :
    Nat → (Int → Option α) → Option (Int → Option α)
  | 0, entries => some entries
  | size + 1, entries => do
    let value ← f (entries off)
    memApplyLocs f (off + 1) size (insert entries off value)

@[expose] def Item.read (item : Item) (localAccess isProtected : Bool) (off : Int) (size : Nat) :
    Option Item := do
  let entries ← memApplyLocs
    (fun entry => applyAccessPerm .read (if localAccess then .self else .cousin) isProtected
      (entry.getD ⟨.lazy, item.defaultPerm⟩)) off size item.entries
  pure { item with entries }

/-- The read instance of `bor_semantics.v:tree_apply_access`. The callback
uses the original whole tree for each numeric-tag relation test. -/
@[expose] def Tree.mapAccess (f : Item → Option Item) : Tree → Option Tree
  | .empty => some .empty
  | .branch item sibling child => do
    let item' ← f item
    let sibling' ← sibling.mapAccess f
    let child' ← child.mapAccess f
    pure (.branch item' sibling' child')

@[expose] def Tree.read (tree : Tree) (calls : List CallId) (tag : Sparse.NumericTag)
    (off : Int) (size : Nat) : Option Tree :=
  tree.mapAccess fun item =>
    item.read (tree.localRead tag item.tag) (protectorActive calls item.protector) off size

abbrev Blocks := Block → Option Tree

@[expose] def Blocks.encode (blocks : Blocks) : Sparse.Blocks :=
  fun b => (blocks b).map (Tree.encode [])

@[expose] def Blocks.contains (blocks : Blocks) (block : Block) (tag : Sparse.NumericTag) : Bool :=
  ((blocks block).map (Tree.contains tag)).getD false

/-- `bor_semantics.v:apply_within_trees`: look up the block, run the tree
operation, then replace the block. Tag presence is a separate premise. -/
@[expose] def Blocks.applyWithin (blocks : Blocks) (block : Block) (f : Tree → Option Tree) :
    Option Blocks := do
  let oldTree ← blocks block
  let newTree ← f oldTree
  pure (insert blocks block newTree)

structure State where
  heap : Sparse.Heap
  blocks : Blocks
  calls : List CallId
  nextTag : Nat
  nextCall : CallId

@[expose] def State.encode (s : State) : Sparse.State :=
  ⟨s.heap, s.blocks.encode, s.calls, s.nextTag, s.nextCall⟩

/-- The per-block part of `defs.v:wf_trees` needed to interpret numeric tag
relationships by paths. -/
@[expose] def Tree.uniqueTags (tree : Tree) : Prop :=
  ((tree.encode []).map fun item => item.info.tag).Nodup

@[expose] def State.uniqueTags (s : State) : Prop :=
  ∀ b tree, s.blocks b = some tree → tree.uniqueTags

/-- The event fields of `lang_base.v:CopyEvt`. -/
structure CopyEvent where
  block : Block
  tag : Sparse.NumericTag
  offset : Int
  size : Nat
  value : Sparse.Value

/-- `expr_semantics.v:CopyBS`. Heap and spawned threads are fixed by the
memory expression constructor. -/
inductive CopyExprStep (heap : Sparse.Heap) :
    Expr → CopyEvent → Sparse.Heap → Expr → List Expr → Prop where
  | copyBS {b off tag size value} : readMem heap b off size = some value →
      CopyExprStep heap (.copy (.place ⟨(b, off), tag, size⟩))
        ⟨b, tag, off, size, value⟩ heap (.val value) []

/-- `bor_semantics.v:CopyIS, ZeroCopyIS`. The event carries the value
produced by the expression step. The borrow check leaves calls and both
freshness counters unchanged. -/
inductive CopyBorStep (s : State) : CopyEvent → Blocks → Prop where
  | copyIS {ev blocks} : s.blocks.contains ev.block ev.tag = true →
      s.blocks.applyWithin ev.block (fun tree => tree.read s.calls ev.tag ev.offset ev.size) =
        some blocks →
      ev.size ≠ 0 → CopyBorStep s ev blocks
  | zeroCopyIS {ev} : ev.size = 0 → CopyBorStep s ev s.blocks

/-- `expr_semantics.v:LetPS`, using the source binder encoding. -/
inductive LetExprStep : Expr → Expr → List Expr → Prop where
  | letPS {binder rhs body result r} : rhs.toResult = some r →
      body.bindResult binder r = result →
      LetExprStep (.letE binder rhs body) result []

/-- `lang.v:base_step` restricted to the actual Let and Copy expression
constructors. `HeadImpureS` composes the steps through a common Copy event. -/
inductive BaseStep : Expr → State → Expr → State → List Expr → Prop where
  | headPure {s e e' spawned} : LetExprStep e e' spawned → BaseStep e s e' s spawned
  | headImpure {s e e' ev heap blocks spawned} :
      CopyExprStep s.heap e ev heap e' spawned → CopyBorStep s ev blocks →
      BaseStep e s e' { s with heap, blocks } spawned

/-- Extend the image of the frozen Copy/Let constructors to arbitrary sparse
inputs, as required by `HeadBounds`. Outside the image of trees with unique
tags, use the sparse Copy/Let rules. -/
@[expose] def EncodedHead : HeadRelation :=
  fun e s e' next spawned =>
    (∃ pre post : State, pre.uniqueTags ∧ pre.encode = s ∧ post.encode = next ∧
      BaseStep e pre e' post spawned) ∨
    ((¬ ∃ pre : State, pre.uniqueTags ∧ pre.encode = s) ∧ CopyBindHead e s e' next spawned)

@[expose] def Tree.items : Tree → List Item
  | .empty => []
  | .branch item sibling child => item :: (sibling.items ++ child.items)

@[expose] def Item.lookup (item : Item) (off : Int) : LazyPermission :=
  (item.entries off).getD ⟨.lazy, item.defaultPerm⟩

@[expose] def Tree.parentChild (tree : Tree) (parent child : Sparse.NumericTag) : Bool :=
  parent == child || tree.strictParent parent child

@[expose] def Item.activeOrProtectedInit (item : Item) (calls : List CallId) (off : Int) : Prop :=
  let p := item.lookup off
  p.permission = .active ∨
    (protectorActive calls item.protector = true ∨ p.permission = .frozen ∨
      p.permission = .reserved false ∨ p.permission = .reserved true) ∧ p.init = .initialized

/-- `defs.v:item_wf`, with finite support for the permission lookup graph. -/
structure ItemWF (item : Item) (nextTag : Sparse.NumericTag) (nextCall : CallId) : Prop where
  entriesFinite : Sparse.FiniteSupport item.entries
  tagFresh : item.tag < nextTag
  protectorFresh : ∀ prot, item.protector = some prot → prot.call < nextCall
  defaultValid : item.defaultPerm ≠ .active
  reservedIM : ∀ off, item.protector.isSome = true → (item.lookup off).permission ≠ .reservedIM
  initialized : ∀ off perm, item.entries off = some perm → perm.WellFormed
  reachable : ∀ off perm, item.entries off = some perm → item.defaultPerm ≠ .disabled →
    Sparse.permissionReaches item.defaultPerm perm.permission

/-- `defs.v:tree_root_compatible` and `root_invariant`. -/
@[expose] def Tree.rootCompatible (heap : Sparse.Heap) (b : Block) : Tree → Prop
  | .empty => False
  | .branch item sibling _ =>
    sibling = .empty ∧ item.protector = none ∧ item.defaultPerm = .disabled ∧
      ∀ off, match item.entries off with
      | some ⟨.initialized, .active⟩ => heap (b, off) ≠ none
      | some ⟨.lazy, .disabled⟩ | none => heap (b, off) = none
      | _ => False

/-- `defs.v:state_wf` on the ordered tree and numeric-tag tests. The first
four fields record the finite-map, positive-block and call-set encodings. -/
structure StateWF (s : State) : Prop where
  blocksFinite : Sparse.FiniteSupport s.blocks
  heapFinite : Sparse.FiniteSupport s.heap
  positiveBlocks : ∀ b tree, s.blocks b = some tree → 0 < b
  callsUnique : s.calls.Nodup
  sameBlocks : ∀ b, (s.blocks b).isSome = true ↔ ∃ off, s.heap (b, off) ≠ none
  uniqueTags : s.uniqueTags
  tagsUnique : ∀ b c tag, s.blocks.contains b tag = true → s.blocks.contains c tag = true → b = c
  moreInit : ∀ b tree, s.blocks b = some tree → ∀ parent ∈ tree.items, ∀ child ∈ tree.items,
    tree.parentChild parent.tag child.tag = true → ∀ off,
    (child.lookup off).init = .initialized → (parent.lookup off).init = .initialized
  moreActive : ∀ b tree, s.blocks b = some tree → ∀ parent ∈ tree.items, ∀ child ∈ tree.items,
    tree.parentChild parent.tag child.tag = true → ∀ off,
    (child.lookup off).permission = .active → (parent.lookup off).permission = .active
  protectedParents : ∀ b tree, s.blocks b = some tree →
    ∀ parent ∈ tree.items, ∀ child ∈ tree.items, tree.parentChild parent.tag child.tag = true →
    ∀ off, (child.lookup off).init = .initialized →
      protectorActive s.calls child.protector = true → (parent.lookup off).permission ≠ .disabled
  noActiveCousins : ∀ b tree, s.blocks b = some tree →
    ∀ first ∈ tree.items, ∀ second ∈ tree.items, tree.parentChild first.tag second.tag = false →
    tree.parentChild second.tag first.tag = false → ∀ off,
    first.activeOrProtectedInit s.calls off → (second.lookup off).permission ≠ .active
  items : ∀ b tree, s.blocks b = some tree → ∀ item ∈ tree.items, ItemWF item s.nextTag s.nextCall
  root : ∀ b tree, s.blocks b = some tree → tree.rootCompatible s.heap b
  callsFresh : ∀ call ∈ s.calls, call < s.nextCall

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen
