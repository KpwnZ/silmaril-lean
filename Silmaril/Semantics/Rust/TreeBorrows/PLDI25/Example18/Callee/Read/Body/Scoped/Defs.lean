module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped

open OpenCall (ScalarRel callExpr seq)

/-- The explicit child scope uses the frozen let, InitCall, Call and EndCall
forms. The parent binds the result before closing the child. -/
@[expose] def opening (id : Source.Expr) (arg : Source.Result) : Source.Expr :=
  .letE (some "childCall") id
    (.letE (some "nested") (callExpr "h" arg) (seq (.endCall (.var "childCall")) (.var "nested")))

@[expose] def entry (arg : Source.Result) : Source.Expr := opening .initCall arg

@[expose] def inside (child : CallId) (body : Source.Expr) : Source.Expr :=
  .letE (some "nested") body (seq (.endCall (.val [.callId child])) (.var "nested"))

@[expose] def exit (child : CallId) (value : Sparse.Scalar) : Source.Expr :=
  seq (.endCall (.val [.callId child])) (.val [value])

/-- A child whose flat body has introduced no protector can run the empty
EndCall plan. Only the live call list changes at that step. -/
@[expose] def closed (state : Sparse.State) (child : CallId) : Sparse.State :=
  { state with calls := state.calls.filter (· != child) }

structure EmptyChild (owners : CallMap) (child : CallId) (t s : Sparse.State) : Prop where
  outside : owners child = none
  target : Entry.NoProtector t child
  source : Entry.NoProtector s child

/-- The owner map and all parent world facts during the child call. The
empty footprint is a runtime fact on each side. -/
structure OpenWorld (writes : Sparse.Place → Prop) (rel : ScalarRel)
    (view : HeapletView) (owners : CallMap) (parent child : CallId) (tag : Tag)
    (cell loc : Location) (phase : Permission) (t s : Sparse.State) : Prop where
  world : Callee.World writes rel view (Entry.ownCall owners child []) parent tag cell loc phase t s
  empty : EmptyChild owners child t s

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped
