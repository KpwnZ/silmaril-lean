module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Defs

/-!
# The literal entry retag in PLDI 2025 Example 18

The material in `examples/protected/mutable_reorder_write_up_activated_paper.v:74–93`
copies the local pointer, retags it as `MutRef TyFrz` at function entry, and
writes the fresh pointer back. The retag inserts the lazy child before its
implicit read, as in `bor_semantics.v:780–809,934–946`.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry

/-- The freshly allocated tag is a child of the actual accessed path.
Its sparse entries start empty, independently of the retag range. -/
@[expose] def newChild (parent : Tag) (fresh : Sparse.NumericTag) (call : CallId) : Sparse.Item :=
  ⟨⟨fresh, parent, retagProtector .mutable .fnEntry call, .reserved false⟩, fun _ => none⟩

/-- In the frozen encoding the parent is followed by its sibling forest
and then by its child forest. Find the boundary between those forests by
path, and insert the new first child there (`tree.v:141–151`). -/
@[expose] def beforeChildren (parent : Sparse.Item) (item : Sparse.Item) : Bool :=
  parent.info.ancestors.isPrefixOf item.info.ancestors &&
    !parent.info.path.isPrefixOf item.info.ancestors

@[expose] def insertChild (parent child : Sparse.Item) (tree : Sparse.Tree) : Sparse.Tree :=
  let earlier := fun (item : Sparse.Item) => item.info.tag != parent.info.tag
  match tree.dropWhile earlier with
  | [] => tree
  | found :: rest =>
    tree.takeWhile earlier ++ found :: rest.takeWhile (beforeChildren parent) ++
      child :: rest.dropWhile (beforeChildren parent)

/-- The literal one-scalar mutable function-entry borrow event. Perform
`create_child` with the next numeric tag and then run the existing positive-size
read on the new child. The heap and live call set stay unchanged. -/
@[expose] def retag (s : Sparse.State) (loc : Location)
    (old : Sparse.NumericTag) (call : CallId) : Option Sparse.State := do
  if !s.calls.contains call then none else
    let tree ← s.blocks loc.1
    let parent ← tree.find? (fun item => item.info.tag == old)
    if tree.any (fun item => item.info.tag == s.nextTag) then none else
      let inserted := replaceBlock s.blocks loc.1 (insertChild parent (newChild parent.info.path s.nextTag call) tree)
      let blocks ← inserted.read s.calls ⟨loc, s.nextTag, 1⟩
      return { s with blocks, nextTag := s.nextTag + 1 }

@[expose] def initCall (s : Sparse.State) : Sparse.State :=
  { s with calls := s.nextCall :: s.calls, nextCall := s.nextCall + 1 }

inductive Head (program : OpenCall.Program) : Source.HeadRelation where
  | initCallIS (s : Sparse.State) :
      Head program .initCall s (.val [.callId s.nextCall]) (initCall s) []
  | retagIS {s s' loc old call} : retag s loc old call = some s' →
      Head program (.retag (.val [.pointer loc old]) (.val [.callId call]) .mutable false 1 .fnEntry)
        s (.val [.pointer loc s.nextTag]) s' []
  | copyBind {e s e' s' spawned} :
      Source.CopyBindHead e s e' s' spawned → Head program e s e' s' spawned
  | openCall {e s e' s' spawned} :
      OpenCall.Head program e s e' s' spawned → Head program e s e' s' spawned

/-- The literal fragment after allocating and initializing `x` and substituting
the place into `retag_place`. -/
@[expose] def retagThen (cell : Sparse.Place) (call : CallId) (body : Source.Expr) : Source.Expr :=
  OpenCall.seq
    (.write (.place cell) (.retag (.copy (.place cell)) (.val [.callId call]) .mutable false 1 .fnEntry))
    body

/-- The literal caller expression reached once the new pointer is stored. -/
@[expose] def beforeF (cell : Sparse.Place) (call : CallId)
    (argF argG : Source.Result) (isTarget : Bool) : Source.Expr :=
  OpenCall.seq (OpenCall.callExpr "f" argF) (OpenCall.afterF cell call argG isTarget)

/-- An owned incoming scalar whose borrow allocation consists of its public
root alone. Other allocations and live calls can have arbitrary related trees. -/
structure RootReferent (s : Sparse.State) (loc : Location) (old : Sparse.NumericTag) : Prop where
  allocated : (s.heap loc).isSome = true
  root : ∃ item, s.blocks loc.1 = some [item] ∧ item.info.tag = old

/-- Explicit byte entries left intact by the implicit read from a fresh
sibling. A lazy Disabled entry is allowed even under a live protector. -/
@[expose] def StableAliasAt (item : Sparse.Item) (off : Int) : Prop :=
  item.entries off = some ⟨.lazy, .disabled⟩ ∨
    ∃ init, item.entries off = some ⟨init, .frozen⟩

/-- An incoming allocation root, followed by old aliases with stable
entries at the retagged byte. Other bytes can carry arbitrary well-formed
permissions and protectors. -/
structure RootWithAliases (s : Sparse.State) (loc : Location) (old : Sparse.NumericTag) : Prop where
  allocated : (s.heap loc).isSome = true
  tree : ∃ root aliases, s.blocks loc.1 = some (root :: aliases) ∧
    root.info.tag = old ∧ root.info.ancestors = [] ∧
    ∀ item ∈ aliases, StableAliasAt item loc.2

/-- The child after the one-byte implicit read. All other offsets use the
original lazy Reserved default. -/
@[expose] def reservedChild (parent : Tag) (fresh : Sparse.NumericTag) (call : CallId)
    (off : Int) : Sparse.Item :=
  { newChild parent fresh call with
    entries := fun o => if o = off then some ⟨.initialized, .reserved false⟩ else none }

/-- The exact successful mutable reborrow of a singleton root allocation. -/
@[expose] def retagRoot (s : Sparse.State) (loc : Location) (old : Sparse.NumericTag)
    (call : CallId) (root : Sparse.Item) : Sparse.State :=
  { s with blocks := replaceBlock s.blocks loc.1 [root, reservedChild [old] s.nextTag call loc.2]
           nextTag := s.nextTag + 1 }

/-- Exact before/after replay of the retained nodes of the selected block. -/
structure RetagReplay (before after : Sparse.State) (loc : Location) (old via : Sparse.NumericTag)
    (call : CallId) : Prop where
  ordered : ∃ root aliases, before.blocks loc.1 = some (root :: aliases) ∧
    root.info.tag = old ∧ root.info.ancestors = [] ∧
    after.blocks loc.1 = some (root :: reservedChild [old] via call loc.2 :: aliases)
  heapAt : after.heap loc = before.heap loc

/-- The pure tag validity consequence of the incoming call-map interpretation. -/
@[expose] def OwnersBelow (owners : CallMap) (nextTag : Sparse.NumericTag) : Prop :=
  ∀ c payload path loc, owners c = some payload → (path, loc) ∈ payload →
    ∃ n, path.getLast? = some n ∧ n < nextTag

/-- The real freshness invariant before the function-entry retag. An empty
logical token alone does not establish this runtime property. -/
@[expose] def NoProtector (s : Sparse.State) (call : CallId) : Prop :=
  ∀ b tree, s.blocks b = some tree → ∀ item ∈ tree,
    item.info.protector.map Protector.call ≠ some call

@[expose] def ownCall (owners : CallMap) (call : CallId) (payload : List (Tag × Location)) : CallMap :=
  fun c => if c = call then some payload else owners c

/-- The initialized snapshot of the literal mutable function-entry retag. -/
structure ReservedRetag (s : Sparse.State) (call : CallId) (tag : Tag) (loc : Location) : Prop where
  protectedEntry : ∃ tree item, s.blocks loc.1 = some tree ∧ item ∈ tree ∧
    item.info.path = tag ∧ item.info.protector = some ⟨call, .strong⟩ ∧
    item.effective loc.2 = ⟨.initialized, .reserved false⟩
  footprint : ∀ b tree, s.blocks b = some tree → ∀ item ∈ tree, ∀ off,
    item.info.protector.map Protector.call = some call →
    (item.effective off).init = .initialized → b = loc.1 ∧ off = loc.2 ∧ item.info.path = tag

/-- The newly allocated call starts empty, and existing operational protectors
have strictly smaller call ids. -/
structure FreshEntryCall (owners : CallMap) (s : Sparse.State) (call : CallId) : Prop where
  empty : owners call = some []
  fresh : NoProtector s call

/-- The copy, retag and writeback keep the call set and frame the other allocations. -/
structure Outside (referent cell : Block) (before after : Sparse.State) : Prop where
  calls : after.calls = before.calls
  blocks : ∀ b, b ≠ referent → b ≠ cell → after.blocks b = before.blocks b
  heap : ∀ l : Location, l.1 ≠ referent → l.1 ≠ cell → after.heap l = before.heap l

/-- The initialized local pointer cell before the entry retag. -/
structure PointerCell (view : HeapletView) (t s : Sparse.State)
    (cell : Sparse.Place) (loc : Location) (old : Sparse.NumericTag) : Prop where
  size : cell.size = 1
  cleanup : LocalCleanup t s loc cell.location cell.tag
  localAt : view.localAt cell.location
  targetPointer : t.heap cell.location = some (.pointer loc old)
  sourcePointer : s.heap cell.location = some (.pointer loc old)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
