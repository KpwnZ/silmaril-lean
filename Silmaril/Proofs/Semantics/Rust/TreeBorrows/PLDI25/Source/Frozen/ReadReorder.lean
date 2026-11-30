module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.ReadReorder.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen

open Silmaril.Semantics.Rust.TreeBorrows
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25 hiding Expr Tree
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source (Expr Frame RemainingHead adjacentReads fill)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen

private theorem fill_snoc (frames : List Frame) (frame : Frame) (e : Expr) :
    fill (frames ++ [frame]) e = frame.fill (fill frames e) :=
  List.foldl_append

private theorem fill_remaining_not_result {redex : Expr} (head : RemainingHead redex)
    (frames : List Frame) : (fill frames redex).toResult = none := by
  rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, eq⟩
  · cases head <;> rfl
  · rw [eq, List.concat_eq_append, fill_snoc]
    cases frame <;> rfl

private theorem fill_remaining_not_copy {redex : Expr} (head : RemainingHead redex)
    (frames : List Frame) (p : Sparse.Place) : fill frames redex ≠ .copy (.place p) := by
  intro eq
  rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, framesEq⟩
  · change redex = .copy (.place p) at eq
    subst redex
    cases head
  · rw [framesEq, List.concat_eq_append, fill_snoc] at eq
    cases frame <;> simp only [Frame.fill, reduceCtorEq, PLDI25.Expr.copy.injEq] at eq
    have result := fill_remaining_not_result head inner
    rw [eq] at result
    cases result

theorem read_prefix_excludes_remaining_head {x : Option String} {rhs body redex : Expr}
    {frames : List Frame} (decomposition : fill frames redex = .letE x rhs body)
    (operand : (∃ r, rhs.toResult = some r) ∨ (∃ p, rhs = .copy (.place p))) :
    ¬ RemainingHead redex := by
  intro head
  rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, eq⟩
  · change redex = .letE x rhs body at decomposition
    subst redex
    cases head
  · rw [eq, List.concat_eq_append, fill_snoc] at decomposition
    cases frame <;> simp only [Frame.fill, reduceCtorEq, PLDI25.Expr.letE.injEq] at decomposition
    obtain ⟨_, rfl, _⟩ := decomposition
    rcases operand with ⟨r, result⟩ | ⟨p, copied⟩
    · rw [fill_remaining_not_result head inner] at result
      cases result
    · exact fill_remaining_not_copy head inner p copied

private theorem encode_length_eq_of_shape_eq {a b : Tree}
    (shape : a.shape = b.shape) (parentsA parentsB : List Sparse.NumericTag) :
    (a.encode parentsA).length = (b.encode parentsB).length := by
  induction a generalizing b parentsA parentsB with
  | empty => cases b <;> cases shape <;> rfl
  | branch item sibling child ihSibling ihChild =>
    cases b with
    | empty => cases shape
    | branch other next descendants =>
      change Tree.Shape.branch sibling.shape child.shape =
        .branch next.shape descendants.shape at shape
      obtain ⟨hs, hc⟩ := Tree.Shape.branch.inj shape
      simp [Tree.encode, ihSibling hs parentsA parentsB,
        ihChild hc (parentsA ++ [item.tag]) (parentsB ++ [other.tag])]

private theorem tree_eq_of_encode_eq {a b : Tree} (parents : List Sparse.NumericTag)
    (shape : a.shape = b.shape) (encoded : a.encode parents = b.encode parents) : a = b := by
  induction a generalizing b parents with
  | empty => cases b <;> cases shape <;> rfl
  | branch item sibling child ihSibling ihChild =>
    cases b with
    | empty => cases shape
    | branch other next descendants =>
      change Tree.Shape.branch sibling.shape child.shape =
        .branch next.shape descendants.shape at shape
      obtain ⟨hs, hc⟩ := Tree.Shape.branch.inj shape
      obtain ⟨items, rest⟩ := List.cons.inj encoded
      have sameItem : item = other := by
        cases item
        cases other
        simpa [Item.encode, and_assoc] using items
      subst other
      obtain ⟨siblings, children⟩ := List.append_inj rest
        (encode_length_eq_of_shape_eq hs parents parents)
      rw [ihSibling parents hs siblings, ihChild (parents ++ [item.tag]) hc children]

theorem state_eq_of_encode_eq {s post : State} (shapes : s.blockShapes = post.blockShapes)
    (encoded : s.encode = post.encode) : s = post := by
  have blocks : s.blocks = post.blocks := by
    funext b
    have shape := congrFun shapes b
    have enc := congrArg (fun state : Sparse.State => state.blocks b) encoded
    change (s.blocks b).map Tree.shape = (post.blocks b).map Tree.shape at shape
    change (s.blocks b).map (Tree.encode []) = (post.blocks b).map (Tree.encode []) at enc
    cases hs : s.blocks b <;> cases hp : post.blocks b <;> simp [hs, hp] at shape enc ⊢
    exact tree_eq_of_encode_eq [] shape enc
  cases s
  cases post
  simp_all [State.encode]

private theorem map_access_preserves_shape (f : Item → Option Item)
    {tree post : Tree} (access : tree.mapAccess f = some post) : post.shape = tree.shape := by
  induction tree generalizing post with
  | empty =>
    cases access
    rfl
  | branch item sibling child ihSibling ihChild =>
    unfold Tree.mapAccess at access
    cases h : f item <;> cases hs : sibling.mapAccess f <;> cases hc : child.mapAccess f <;>
      simp [h, hs, hc, Bind.bind, Option.bind, Pure.pure] at access
    subst post
    simp [Tree.shape, ihSibling hs, ihChild hc]

private theorem copy_preserves_block_shapes {s : State} {heap : Sparse.Heap} {ev : CopyEvent}
    {blocks : Blocks}
    (access : s.blocks.applyWithin ev.block (fun tree => tree.read s.calls ev.tag ev.offset ev.size) =
      some blocks) : ({ s with heap, blocks }).blockShapes = s.blockShapes := by
  unfold Blocks.applyWithin at access
  cases lookup : s.blocks ev.block with
  | none => simp [lookup, Bind.bind, Option.bind] at access
  | some tree =>
    cases read : tree.read s.calls ev.tag ev.offset ev.size with
    | none => simp [lookup, read, Bind.bind, Option.bind] at access
    | some next =>
      simp [lookup, read, Bind.bind, Option.bind, Pure.pure] at access
      subst blocks
      have sameShape := map_access_preserves_shape _ read
      funext b
      by_cases eq : b = ev.block <;>
        simp [State.blockShapes, Source.Frozen.insert, eq, lookup, sameShape]

private theorem base_step_preserves_block_shapes {s post : State} {e e' : Expr}
    {spawned : List Expr} (step : BaseStep e s e' post spawned) :
    post.blockShapes = s.blockShapes := by
  cases step with
  | headPure => rfl
  | headImpure _ bor =>
    cases bor with
    | zeroCopyIS => rfl
    | copyIS _ access _ => exact copy_preserves_block_shapes access

theorem prim_step_encode_iff (s : State) (unique : s.uniqueTags)
    (e e' : Expr) (next : Sparse.State) (spawned : List Expr) :
    Source.PrimStep EncodedHead e s.encode e' next spawned ↔
      ∃ post, post.encode = next ∧ PrimStep e s e' post spawned := by
  constructor
  · rintro ⟨frames, redex, reduct, src, dst, head⟩
    obtain ⟨post, enc, step⟩ := (encoded_head_iff s unique redex reduct next spawned).mp head
    exact ⟨post, enc, frames, redex, reduct, src, dst, step⟩
  · rintro ⟨post, enc, frames, redex, reduct, src, dst, head⟩
    exact ⟨frames, redex, reduct, src, dst,
      (encoded_head_iff s unique redex reduct next spawned).mpr ⟨post, enc, head⟩⟩

theorem read_prefix_prim_step_encode_iff (s : State) (unique : s.uniqueTags)
    (x : Option String) (rhs body e' : Expr) (next : Sparse.State) (spawned : List Expr)
    (operand : (∃ r, rhs.toResult = some r) ∨ (∃ p, rhs = .copy (.place p))) :
    Source.PrimStep Source.HeadEnvelope (.letE x rhs body) s.encode e' next spawned ↔
      ∃ post, post.encode = next ∧ PrimStep (.letE x rhs body) s e' post spawned := by
  rw [← prim_step_encode_iff s unique]
  constructor
  · rintro ⟨frames, redex, reduct, src, dst, checked | remaining⟩
    · exact ⟨frames, redex, reduct, src, dst, encoded_head_bounds.includes checked⟩
    · exact False.elim (read_prefix_excludes_remaining_head src.symm operand remaining)
  · rintro ⟨frames, redex, reduct, src, dst, head⟩
    exact ⟨frames, redex, reduct, src, dst, encoded_head_bounds.invert head⟩

private theorem prim_step_preserves_unique_tags {s post : State} (unique : s.uniqueTags)
    {e e' : Expr} {spawned : List Expr} (step : PrimStep e s e' post spawned) : post.uniqueTags := by
  obtain ⟨_, _, _, _, _, head⟩ := step
  exact base_step_preserves_unique_tags unique head

theorem steps_preserve_block_shapes (n : Nat) {e last : Expr} {s final : State}
    (run : Steps n e s last final) : final.blockShapes = s.blockShapes := by
  induction n generalizing e s with
  | zero =>
    obtain ⟨_, rfl⟩ := run
    rfl
  | succ n ih =>
    obtain ⟨_, _, ⟨_, _, _, _, _, head⟩, rest⟩ := run
    exact (ih rest).trans (base_step_preserves_block_shapes head)

theorem steps_encode_iff (n : Nat) (s : State) (unique : s.uniqueTags)
    (e last : Expr) (final : Sparse.State) :
    Source.Steps EncodedHead n e s.encode last final ↔
      ∃ post, post.encode = final ∧ Steps n e s last post := by
  induction n generalizing e s with
  | zero =>
    constructor
    · rintro ⟨rfl, eq⟩
      exact ⟨s, eq, rfl, rfl⟩
    · rintro ⟨post, eq, sameExpr, sameState⟩
      exact ⟨sameExpr, congrArg State.encode sameState |>.trans eq⟩
  | succ n ih =>
    constructor
    · rintro ⟨e', next, step, rest⟩
      obtain ⟨post, rfl, head⟩ := (prim_step_encode_iff s unique e e' next []).mp step
      obtain ⟨endpoint, enc, run⟩ := (ih post (prim_step_preserves_unique_tags unique head) e').mp rest
      exact ⟨endpoint, enc, e', post, head, run⟩
    · rintro ⟨endpoint, enc, e', post, step, rest⟩
      exact ⟨e', post.encode, (prim_step_encode_iff s unique e e' post.encode []).mpr ⟨post, rfl, step⟩,
        (ih post (prim_step_preserves_unique_tags unique step) e').mpr ⟨endpoint, enc, rest⟩⟩

theorem no_termination_encode_iff (n : Nat) (s : State) (unique : s.uniqueTags) (e : Expr) :
    Source.NoTerminationWithin EncodedHead e s.encode n ↔ NoTerminationWithin e s n := by
  induction n generalizing e s with
  | zero => exact ⟨fun _ => .zero, fun _ => .zero⟩
  | succ n ih =>
    constructor
    · intro stops
      cases stops with
      | succ nonresult next =>
        refine .succ nonresult fun e' post step => ?_
        have encoded := (prim_step_encode_iff s unique e e' post.encode []).mpr ⟨post, rfl, step⟩
        exact (ih post (prim_step_preserves_unique_tags unique step) e').mp (next e' post.encode encoded)
    · intro stops
      cases stops with
      | succ nonresult next =>
        refine .succ nonresult fun e' encoded step => ?_
        obtain ⟨post, rfl, concrete⟩ := (prim_step_encode_iff s unique e e' encoded []).mp step
        exact (ih post (prim_step_preserves_unique_tags unique concrete) e').mpr (next e' post concrete)

private theorem steps_of_same_endpoint {n : Nat} {e e' last : Expr} {s final : State}
    (unique : s.uniqueTags) (run : Steps n e s last final)
    (swap : Source.Steps EncodedHead n e s.encode last final.encode →
      Source.Steps EncodedHead n e' s.encode last final.encode) : Steps n e' s last final := by
  have encoded := (steps_encode_iff n s unique e last final.encode).mpr ⟨final, rfl, run⟩
  obtain ⟨post, enc, otherRun⟩ := (steps_encode_iff n s unique e' last final.encode).mp (swap encoded)
  have shapes := (steps_preserve_block_shapes n otherRun).trans (steps_preserve_block_shapes n run).symm
  rwa [state_eq_of_encode_eq shapes enc] at otherRun

theorem read_reorder_four_concrete (x y : String) (a b : Sparse.Place) (body : Expr)
    (distinct : x ≠ y) :
    EventuallyEqualAt (adjacentReads x y a b body) (adjacentReads y x b a body) 4 := by
  intro s wf
  obtain ⟨left, right, same⟩ := Source.Frozen.read_reorder_four x y a b body distinct s wf
  exact ⟨(no_termination_encode_iff 4 s wf.uniqueTags _).mp left,
    (no_termination_encode_iff 4 s wf.uniqueTags _).mp right, fun last final =>
      ⟨fun run => steps_of_same_endpoint wf.uniqueTags run (same last final.encode).mp,
        fun run => steps_of_same_endpoint wf.uniqueTags run (same last final.encode).mpr⟩⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen
