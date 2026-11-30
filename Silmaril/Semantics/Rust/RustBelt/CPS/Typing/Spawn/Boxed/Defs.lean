module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Spawn.Join.Thms

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Iris.Std Lifetime Packed

variable {GF : BundledGFunctors} [G : TypeG GF] [TokenG GF]
local bi (IProp GF)

def spawnAfterAlloc (child address : Expr) : Expr :=
  .letIn .anon (.write .na1 address (.lit (.int 0)))
    (.letIn .anon (.fork (.app child [address])) address)

/-- Frozen language-level `spawn` (`lang/lib/spawn.v:9–14`). -/
def spawnBody : Expr :=
  .letIn (.named "c") (.alloc (.lit (.int 2))) (spawnAfterAlloc (.var "f") (.var "c"))

def spawnFn : Value := .recursive .anon [.named "f"] spawnBody rfl

def spawnExpr (child : Value) : Expr := .app spawnFn.toExpr [child.toExpr]

/-- The size-one owning arm of the frozen library join handle. -/
noncomputable def joinHandleOwnership (ty : PackedType GF) : Ownership GF
  | tid, [.lit (.loc c)] => joinHandle c (fun r => packedBox ty tid [r])
  | _, _ => iprop(False)

theorem join_handle_size (ty : PackedType GF) : OwnershipHasSize (joinHandleOwnership ty) 1 := by
  intro tid vs
  unfold joinHandleOwnership
  split
  · exact pure_intro rfl
  · exact false_elim

/-- Frozen `join_handle` (`typing/lib/spawn.v:13–29)). Sharing is True,
and the ownership at a singleton location contains the linear handle. -/
noncomputable def joinHandleType (ty : PackedType GF) : PackedType GF :=
  packPointee {
    own := joinHandleOwnership ty
    shared := fun _ _ _ => iprop(True)
    shared_persistent := by intro κ tid l; infer_instance
    share := by
      intro κ tid l q E _
      iintro _ _ Htok
      imodintro
      iframe Htok
    shorten := by
      intro κ κ' tid l
      iintro _ _
      itrivial
  } 1 (join_handle_size ty)

def joinHandleWf (ty : PackedType GF) (wf : TyWf ty) : TyWf (joinHandleType ty) :=
  ⟨wf.lfts, wf.wfE⟩

def boxHandleOutput (ret : Option Expr) (box : Expr) : Expr :=
  match ret with
  | none => box
  | some k => .app k [box]

def boxHandleTailWith (ret : Option Expr) (handle : Expr) : Expr :=
  .letIn (.named "r") (newExpr 1)
    (.letIn .anon (.write .na1 (.var "r") handle) (boxHandleOutput ret (.var "r")))

def boxHandleTail (handle : Expr) : Expr := boxHandleTailWith none handle

/-- The allocating fragment of the frozen typed wrapper's `letalloc`
(`lang/lib/new_delete.v:44–46`). -/
def spawnBoxWith (ret : Option Expr) (child : Expr) : Expr :=
  .letIn (.named "join") (.app spawnFn.toExpr [child]) (boxHandleTailWith ret (.var "join"))

def spawnBoxExpr (child : Value) : Expr := spawnBoxWith none child.toExpr

def joinBoxAfterLoad (k box handle : Expr) : Expr :=
  .letIn (.named "r") (.app joinFn.toExpr [handle])
    (.letIn .anon (deleteExpr 1 box) (.app k [.var "r"]))

def joinBoxBody (k box : Expr) : Expr :=
  .letIn (.named "c'") (.read .na1 box) (joinBoxAfterLoad k box (.var "c'"))

/-- Frozen typed-library join code (`typing/lib/spawn.v:116–120`).
The protocol join frees the inner two-cell block. The wrapper deletes
the outer one-cell box and jumps to the return continuation. -/
def joinBoxFn : Value :=
  .recursive .anon [.named "return", .named "c"] (joinBoxBody (.var "return") (.var "c")) rfl

def joinBoxExpr (k box : Value) : Expr := .app joinBoxFn.toExpr [k.toExpr, box.toExpr]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
