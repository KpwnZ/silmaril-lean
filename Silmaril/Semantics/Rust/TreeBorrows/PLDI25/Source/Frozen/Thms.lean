module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen

/-- `bor_semantics.v:range'_contains` at a signed offset. -/
theorem mem_offsets (p : Sparse.Place) (key : Int) :
    key ∈ p.offsets ↔ p.location.2 ≤ key ∧ key < p.location.2 + (p.size : Int) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.mem_offsets p key

/-- The range traversal fails exactly when one covered lookup cannot be
updated. On success, each covered entry is explicitly inserted and each
other lookup is unchanged. See `bor_semantics.v:mem_apply_range'_spec` and
`mem_apply_range'_success_condition`. -/
theorem mem_apply_locs {α : Type} (f : Option α → Option α) (p : Sparse.Place)
    (entries : Int → Option α) :
    memApplyLocs f p.location.2 p.size entries =
      if p.offsets.all (fun key => (f (entries key)).isSome) then
        some (fun key => if key ∈ p.offsets then f (entries key) else entries key)
      else none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.mem_apply_locs f p entries

/-- The tag test and `bor_semantics.v:apply_within_trees` read commute with
flattening the ordered tree. The equation compares the whole block map,
including all absent blocks and unaffected entries. -/
theorem read_blocks (blocks : Blocks) (calls : List CallId) (p : Sparse.Place)
    (unique : ∀ tree, blocks p.location.1 = some tree → tree.uniqueTags) :
    blocks.encode.read calls p =
      if blocks.contains p.location.1 p.tag then
        (blocks.applyWithin p.location.1
          (fun tree => tree.read calls p.tag p.location.2 p.size)).map Blocks.encode
      else none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.read_blocks blocks calls p unique

/-- Both directions of the head correspondence for `LetPS`, `CopyBS` with
`CopyIS`, and `CopyBS` with `ZeroCopyIS`. -/
theorem base_step_iff (s : State) (unique : s.uniqueTags)
    (e e' : Expr) (next : Sparse.State) (spawned : List Expr) :
    (∃ post, post.encode = next ∧ BaseStep e s e' post spawned) ↔
      CopyBindHead e s.encode e' next spawned :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.base_step_iff s unique e e' next spawned

/-- On any encoded input with unique tags, every encoded head step is
realized by the frozen constructors from that very input. -/
theorem encoded_head_iff (s : State) (unique : s.uniqueTags)
    (e e' : Expr) (next : Sparse.State) (spawned : List Expr) :
    EncodedHead e s.encode e' next spawned ↔
      ∃ post, post.encode = next ∧ BaseStep e s e' post spawned :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.encoded_head_iff s unique e e' next spawned

theorem encoded_head_bounds : HeadBounds EncodedHead :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.encoded_head_bounds

/-- A concrete Copy or Let remains in the domain where `encoded_head_iff` applies. -/
theorem base_step_preserves_unique_tags {s post : State} (unique : s.uniqueTags)
    {e e' : Expr} {spawned : List Expr} (step : BaseStep e s e' post spawned) :
    post.uniqueTags :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.base_step_preserves_unique_tags unique step

/-- Transport the clauses of the Lean encoding of `defs.v:state_wf` to the
flat state used by the Example 19 endpoint proof. -/
theorem state_wf_encode (s : State) (wf : Frozen.StateWF s) : Source.StateWF s.encode :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.state_wf_encode s wf

/-- The four-step observation of `read_read_reorder/read_reorder.v:read_reorder`
on an encoded ordered-tree state, with the frozen Copy and Let heads. -/
theorem read_reorder_four (x y : String) (a b : Sparse.Place) (body : Expr)
    (distinct : x ≠ y) (s : State) (wf : Frozen.StateWF s) :
    NoTerminationWithin EncodedHead (adjacentReads x y a b body) s.encode 4 ∧
    NoTerminationWithin EncodedHead (adjacentReads y x b a body) s.encode 4 ∧
    ∀ last final, Steps EncodedHead 4 (adjacentReads x y a b body) s.encode last final ↔
      Steps EncodedHead 4 (adjacentReads y x b a body) s.encode last final :=
  read_reorder_four_of_head_bounds encoded_head_bounds x y a b body distinct s.encode
    (state_wf_encode s wf)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen
