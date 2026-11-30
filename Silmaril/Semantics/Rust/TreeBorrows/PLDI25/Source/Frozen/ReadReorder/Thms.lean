module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.ReadReorder.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.ReadReorder

/-!
# Ordered-tree endpoints for PLDI 2025 Example 19

The sources are `read_read_reorder/equivalence_def.v:nsteps`,
`no_termination_within`, and `eventually_equal`, and
`read_read_reorder/read_reorder.v:prim_step_let_inv`, `prim_step_copy_inv`,
`read_reorder_onesided`, `read_example_no_termination`, and `read_reorder` in
the ZIP pinned in `PLDI25.Defs`.

The other expression constructors of `expr_semantics.v:pure_expr_step` and
`mem_expr_step` are excluded by their input shapes at each of the four sites.
`CopyBS` emits `CopyEvt`, the event index of `CopyIS` and `ZeroCopyIS` in
`bor_semantics.v:bor_step`. `LetPS` takes the pure branch of `lang.v:base_step`.
Thus the behavior of these sites is independent of the function table. This
formalizes the prefix on Lean representations of the frozen definitions.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen

/-- Every decomposition of either literal prefix site excludes all the other
pure and memory expression constructors. The prefix alternates between the
two RHS forms, with an arbitrary unevaluated let body at each site. -/
theorem read_prefix_excludes_remaining_head {x : Option String} {rhs body redex : Expr}
    {frames : List Frame} (decomposition : fill frames redex = .letE x rhs body)
    (operand : (∃ r, rhs.toResult = some r) ∨ (∃ p, rhs = .copy (.place p))) :
    ¬ RemainingHead redex :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.read_prefix_excludes_remaining_head
    decomposition operand

/-- Flattening is injective between states with the same ordered block shapes.
This recovers every field of the endpoint, including explicit map entries. -/
theorem state_eq_of_encode_eq {s post : State} (shapes : s.blockShapes = post.blockShapes)
    (encoded : s.encode = post.encode) : s = post :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.state_eq_of_encode_eq shapes encoded

/-- The checked head-step correspondence under a common evaluation context. -/
theorem prim_step_encode_iff (s : State) (unique : s.uniqueTags)
    (e e' : Expr) (next : Sparse.State) (spawned : List Expr) :
    Source.PrimStep EncodedHead e s.encode e' next spawned ↔
      ∃ post, post.encode = next ∧ PrimStep e s e' post spawned :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.prim_step_encode_iff s unique e e' next spawned

/-- At either literal prefix site, the upper bound that admits every remaining
input shape has exactly the same steps as the checked Copy and Let heads. -/
theorem read_prefix_prim_step_encode_iff (s : State) (unique : s.uniqueTags)
    (x : Option String) (rhs body e' : Expr) (next : Sparse.State) (spawned : List Expr)
    (operand : (∃ r, rhs.toResult = some r) ∨ (∃ p, rhs = .copy (.place p))) :
    Source.PrimStep Source.HeadEnvelope (.letE x rhs body) s.encode e' next spawned ↔
      ∃ post, post.encode = next ∧ PrimStep (.letE x rhs body) s e' post spawned :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.read_prefix_prim_step_encode_iff
    s unique x rhs body e' next spawned operand

theorem steps_preserve_block_shapes (n : Nat) {e last : Expr} {s final : State}
    (run : Steps n e s last final) : final.blockShapes = s.blockShapes :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.steps_preserve_block_shapes n run

/-- Encode or reify an entire non-spawning chain from the given ordered state. -/
theorem steps_encode_iff (n : Nat) (s : State) (unique : s.uniqueTags)
    (e last : Expr) (final : Sparse.State) :
    Source.Steps EncodedHead n e s.encode last final ↔
      ∃ post, post.encode = final ∧ Steps n e s last post :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.steps_encode_iff n s unique e last final

theorem no_termination_encode_iff (n : Nat) (s : State) (unique : s.uniqueTags) (e : Expr) :
    Source.NoTerminationWithin EncodedHead e s.encode n ↔ NoTerminationWithin e s n :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.no_termination_encode_iff n s unique e

/-- Each order has the same concrete expression and ordered-tree state after
four steps. On either order, every non-spawning prefix strictly shorter than
four has no result, including when a read blocks the chain. -/
theorem read_reorder_four_concrete (x y : String) (a b : Sparse.Place) (body : Expr)
    (distinct : x ≠ y) :
    EventuallyEqualAt (adjacentReads x y a b body) (adjacentReads y x b a body) 4 :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.read_reorder_four_concrete
    x y a b body distinct

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen
