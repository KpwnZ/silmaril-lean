module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Defs

/-!
# The literal allocation and initialization of Example 18's local pointer

`examples/lib.v:7–12,36–65` allocates one scalar, substitutes the returned
place, writes the incoming pointer and discards the write's poison. The
allocation uses the heap-domain selector from `expr_semantics.v:417–441`
and the positive-block instance in the artifact's `stdpp/infinite.v:117–119`.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation

/-- The positive-block fresh selector is the least positive strict upper
bound on the heap's occupied blocks. The second clause states its exact
result, including an empty heap and heaps with gaps. -/
structure FreshBlock (heap : Sparse.Heap) (block : Block) : Prop where
  above : ∀ loc, (heap loc).isSome = true → loc.1 < block
  attained : block = 1 ∨ ∃ loc, (heap loc).isSome = true ∧ block = loc.1 + 1

@[expose] def cell (s : Sparse.State) (block : Block) : Sparse.Place :=
  ⟨(block, 0), s.nextTag, 1⟩

/-- A one-scalar initial tree has a single unprotected root, explicit
initialized Active at zero, and a lazy Disabled default. -/
@[expose] def root (tag : Sparse.NumericTag) : Sparse.Item :=
  ⟨⟨tag, [], none, .disabled⟩, fun off => if off = 0 then some ⟨.initialized, .active⟩ else none⟩

/-- Use poison for the allocation event and the incoming pointer for the
result of the following checked write. -/
@[expose] def withCell (s : Sparse.State) (block : Block) (value : Sparse.Scalar) : Sparse.State :=
  { s with
    heap := fun l => if l = (block, 0) then some value else s.heap l
    blocks := replaceBlock s.blocks block [root s.nextTag]
    nextTag := s.nextTag + 1 }

@[expose] def localView (view : HeapletView) (loc : Location) : HeapletView :=
  { view with localAt := fun l => l = loc ∨ view.localAt l }

/-- The literal combined `AllocBS`/`AllocIS` step and the previously checked
entry fragment. Both use the same primitive evaluation contexts. -/
inductive Head (program : OpenCall.Program) : Source.HeadRelation where
  | alloc {s : Sparse.State} {block : Block} :
      FreshBlock s.heap block → s.blocks block = none →
      Head program (.alloc 1) s (.place (cell s block)) (withCell s block .poison) []
  | entry {e s e' s' spawned} :
      Entry.Head program e s e' s' spawned → Head program e s e' s' spawned

/-- The one-scalar instance of the frozen `new_place` macro. -/
@[expose] def newPlace (value : Sparse.Scalar) : Source.Expr :=
  .letE (some "x") (.alloc 1) (OpenCall.seq (.write (.var "x") (.val [value])) (.var "x"))

/-- The literal `retag_place` macro, with the local place and call as operands. -/
@[expose] def retagPlace (x c : Source.Expr) : Source.Expr :=
  .letE (some "p") x
    (.write (.var "p") (.retag (.copy (.var "p")) c .mutable false 1 .fnEntry))

/-- The continuation of the outer local binding, with its operands still
available for substitution. On literal operands this is `Entry.beforeF`. -/
@[expose] def callsWith (x c : Source.Expr) (argF argG : Source.Result)
    (isTarget : Bool) : Source.Expr :=
  let put := fun n => Expr.write (.deref (.copy x) 1) (.val [.integer n])
  let cleanup := OpenCall.seq (.free x) (OpenCall.seq (.endCall c) (.val []))
  let afterG := if isTarget then cleanup else OpenCall.seq (put 0) cleanup
  OpenCall.seq (OpenCall.callExpr "f" argF)
    (OpenCall.seq (put (if isTarget then 0 else 10)) (OpenCall.seq (OpenCall.callExpr "g" argG) afterG))

@[expose] def localBody (x c : Source.Expr) (argF argG : Source.Result) (isTarget : Bool) : Source.Expr :=
  OpenCall.seq (retagPlace x c) (callsWith x c argF argG isTarget)

@[expose] def callBody (c : Source.Expr) (value : Sparse.Scalar)
    (argF argG : Source.Result) (isTarget : Bool) : Source.Expr :=
  .letE (some "x") (newPlace value) (localBody (.var "x") c argF argG isTarget)

/-- The frozen entry with the three incoming closed results supplied. -/
@[expose] def entryExpr (value : Sparse.Scalar) (argF argG : Source.Result) (isTarget : Bool) :
    Source.Expr :=
  .letE (some "c") .initCall (callBody (.var "c") value argF argG isTarget)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation
