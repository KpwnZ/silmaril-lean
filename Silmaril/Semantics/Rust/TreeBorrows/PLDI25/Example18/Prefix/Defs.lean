module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Defs

/-!
# The local prefix of PLDI 2025 Example 18 after the call to g

The literal places below follow the local pointer copy and dereference at
`examples/protected/mutable_reorder_write_up_activated_paper.v:116–127`.
The optimized target already holds zero at the external scalar. The frozen
rules are `expr_semantics.v:WriteBS, DeallocBS, LetPS`,
`bor_semantics.v:WriteIS, DeallocIS`, and `lang.v:HeadImpureS`.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

/-- The allocation map update for a successful positive-size access. -/
@[expose] def replaceBlock (blocks : Sparse.Blocks) (b : Block)
    (tree : Sparse.Tree) : Sparse.Blocks :=
  fun k => if k = b then some tree else blocks k

@[expose] def storeZero (heap : Sparse.Heap) (loc : Location) : Sparse.Heap :=
  fun l => if l = loc then some (.integer 0) else heap l

/-- In the scalar instance of `DeallocBS`, the location is the entire
allocation. This is the one-element instance of its signed range condition. -/
@[expose] def SingletonCell (heap : Sparse.Heap) (loc : Location) : Prop :=
  ∀ off, (heap (loc.1, off)).isSome = true ↔ off = loc.2

@[expose] def freeCell (s : Sparse.State) (loc : Location) : Sparse.State :=
  { s with heap := fun l => if l = loc then none else s.heap l
           blocks := fun b => if b = loc.1 then none else s.blocks b }

/-- The event includes the addressed place on both sides of `HeadImpureS`.
The size and value of the write are fixed to one scalar and zero. -/
inductive PrefixEvent where
  | writeZero (loc : Location) (tag : Sparse.NumericTag)
  | free (loc : Location) (tag : Sparse.NumericTag)

inductive PrefixExprStep (heap : Sparse.Heap) :
    Source.Expr → PrefixEvent → Sparse.Heap → Source.Expr → List Source.Expr → Prop where
  | writeBS {loc tag} : (heap loc).isSome = true →
      PrefixExprStep heap (.write (.place ⟨loc, tag, 1⟩) (.val [.integer 0]))
        (.writeZero loc tag) (storeZero heap loc) (.val [.poison]) []
  | deallocBS {loc tag} : SingletonCell heap loc →
      PrefixExprStep heap (.free (.place ⟨loc, tag, 1⟩)) (.free loc tag)
        (fun l => if l = loc then none else heap l) (.val [.poison]) []

inductive PrefixBorStep (s : Sparse.State) : PrefixEvent → Sparse.Blocks → Prop where
  | writeIS {loc tag tree next} : s.blocks loc.1 = some tree →
      ProtectedWrite.write tree s.calls ⟨loc, tag, 1⟩ = some next →
      PrefixBorStep s (.writeZero loc tag) (replaceBlock s.blocks loc.1 next)
  | deallocIS {loc tag tree next} : s.blocks loc.1 = some tree →
      ProtectedWrite.write tree s.calls ⟨loc, tag, 1⟩ = some next →
      (∀ item ∈ next, strongProtectorActive s.calls item.info.protector = false) →
      PrefixBorStep s (.free loc tag) (fun b => if b = loc.1 then none else s.blocks b)

inductive PrefixHead : Source.HeadRelation where
  | headImpure {e s e' event heap blocks spawned} :
      PrefixExprStep s.heap e event heap e' spawned →
      PrefixBorStep s event blocks →
      PrefixHead e s e' { s with heap, blocks } spawned
  | letPS {s binder rhs body result} : Expr.toResult rhs = some result →
      PrefixHead (.letE binder rhs body) s (body.bindResult binder result) s []

@[expose] def freeThenExit (localLoc : Location) (localTag : Sparse.NumericTag)
    (call : CallId) : Source.Expr :=
  .letE none (.free (.place ⟨localLoc, localTag, 1⟩)) (exit call)

@[expose] def writeThenFree (loc : Location) (tag : Sparse.NumericTag) (localLoc : Location)
    (localTag : Sparse.NumericTag) (call : CallId) : Source.Expr :=
  .letE none (.write (.place ⟨loc, tag, 1⟩) (.val [.integer 0])) (freeThenExit localLoc localTag call)

/-- The pure, per-scalar projection of the unique Active heaplet and ensuring
access used by `source_write_protected_active`. Well-formedness supplies
the local ancestors and structural witnesses. -/
structure ProtectedScalar (view : HeapletView) (owners : CallMap)
    (source : Sparse.State) (call : CallId) (tag : Tag) (loc : Location) : Prop where
  allocated : (source.heap loc).isSome = true
  uniqueActive : view.uniqueActiveAt tag loc
  owned : owners call = some [(tag, loc)]
  childrenDisabled : ∀ tree, source.blocks loc.1 = some tree → ∀ item ∈ tree,
    accessRelation item.info.path tag = .ancestor true → (item.effective loc.2).permission = .disabled
  cousins : ∀ tree, source.blocks loc.1 = some tree → ∀ item ∈ tree,
    accessRelation item.info.path tag = .cousin →
    let p := item.effective loc.2
    p.init = .lazy ∨ p.permission = .disabled ∨ p.permission = .reservedIM

/-- Pure local heaplet facts left by the calls. The pointer cell's tag is its
only tree item, unprotected and Active at the allocated scalar. -/
structure LocalCell (s : Sparse.State) (loc : Location) (tag : Sparse.NumericTag) : Prop where
  cell : SingletonCell s.heap loc
  root : ∃ item, s.blocks loc.1 = some [item] ∧ item.info.tag = tag ∧
    item.info.protector = none ∧ (item.effective loc.2).permission = .active

/-- The paired local heaplets supplied by the prefix. The freed block is
separate from the external scalar's allocation. -/
structure LocalCleanup (target source : Sparse.State) (external localLoc : Location)
    (localTag : Sparse.NumericTag) : Prop where
  separate : localLoc.1 ≠ external.1
  targetCell : LocalCell target localLoc localTag
  sourceCell : LocalCell source localLoc localTag

@[expose] def HeapletView.free (view : HeapletView) (loc : Location) : HeapletView :=
  { view with localAt := fun l => l ≠ loc ∧ view.localAt l }

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
