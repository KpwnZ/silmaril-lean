module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25 hiding Tree Expr
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen

theorem mem_offsets (p : Sparse.Place) (key : Int) :
    key ∈ p.offsets ↔ p.location.2 ≤ key ∧ key < p.location.2 + (p.size : Int) := by
  simp only [Sparse.Place.offsets, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro bounds
    exact ⟨(key - p.location.2).toNat, by omega, by omega⟩

theorem mem_apply_locs {α : Type} (f : Option α → Option α) (p : Sparse.Place)
    (entries : Int → Option α) :
    memApplyLocs f p.location.2 p.size entries =
      if p.offsets.all (fun key => (f (entries key)).isSome) then
        some (fun key => if key ∈ p.offsets then f (entries key) else entries key)
      else none := by
  obtain ⟨⟨block, off⟩, tag, size⟩ := p
  induction size generalizing off entries with
  | zero => simp [memApplyLocs, Sparse.Place.offsets]
  | succ size ih =>
    let p : Sparse.Place := ⟨(block, off), tag, size + 1⟩
    let tail : Sparse.Place := ⟨(block, off + 1), tag, size⟩
    have offsets : p.offsets = off :: tail.offsets := by
      simp only [p, tail, Sparse.Place.offsets, List.range_succ_eq_map, List.map_cons, List.map_map,
        Function.comp_def, Int.natCast_zero, Int.add_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      omega
    have fresh : off ∉ tail.offsets := by rw [mem_offsets]; dsimp [tail]; omega
    change memApplyLocs f off (size + 1) entries = _
    change _ = if p.offsets.all (fun key => (f (entries key)).isSome) then
      some (fun key => if key ∈ p.offsets then f (entries key) else entries key) else none
    rw [memApplyLocs, offsets, List.all_cons]
    cases lookup : f (entries off) with
    | none => simp
    | some v =>
      change memApplyLocs f tail.location.2 tail.size (Source.Frozen.insert entries off v) = _
      rw [ih (Source.Frozen.insert entries off v) (off + 1)]
      have inserted {key : Int} (mem : key ∈ tail.offsets) :
          Source.Frozen.insert entries off v key = entries key :=
        ite_eq_right (fun (eq : key = off) => fresh (eq ▸ mem))
      have check : tail.offsets.all (fun key => (f (Source.Frozen.insert entries off v key)).isSome) =
          tail.offsets.all (fun key => (f (entries key)).isSome) := by
        apply Bool.eq_iff_iff.mpr
        rw [List.all_eq_true, List.all_eq_true]
        exact forall₂_congr fun _ mem => by rw [inserted mem]
      change (if tail.offsets.all (fun key => (f (Source.Frozen.insert entries off v key)).isSome) then
        some (fun key => if key ∈ tail.offsets then f (Source.Frozen.insert entries off v key)
          else Source.Frozen.insert entries off v key) else none) = _
      rw [check]
      simp only [Option.isSome_some, Bool.true_and]
      split
      · congr 1
        funext key
        by_cases inside : key ∈ tail.offsets
        · simp [inside, inserted inside]
        · by_cases first : key = off
          · simp [first, fresh, Source.Frozen.insert, lookup]
          · simp [first, inside, Source.Frozen.insert]
      · rfl

private theorem encode_tags (tree : Tree) (ancestors : List Sparse.NumericTag) :
    (tree.encode ancestors).map (fun item => item.info.tag) =
      (tree.encode []).map (fun item => item.info.tag) := by
  induction tree generalizing ancestors with
  | empty => rfl
  | branch item sibling child ihSibling ihChild =>
    simp only [Tree.encode, List.map_cons, List.map_append, Item.encode]
    rw [ihSibling ancestors, ihChild (ancestors ++ [item.tag]), ihChild ([] ++ [item.tag])]

private theorem contains_iff (tree : Tree) (ancestors : List Sparse.NumericTag)
    (tag : Sparse.NumericTag) :
    tree.contains tag = true ↔ tag ∈ (tree.encode ancestors).map (fun item => item.info.tag) := by
  induction tree generalizing ancestors with
  | empty => simp [Tree.contains, Tree.encode]
  | branch item sibling child ihSibling ihChild =>
    simp only [Tree.contains, Bool.or_eq_true, beq_iff_eq, ihSibling ancestors,
      ihChild (ancestors ++ [item.tag]), Tree.encode, List.map_cons, List.map_append,
      List.mem_cons, List.mem_append, Item.encode, or_assoc, eq_comm (a := tag)]

private theorem ancestor_of_mem (tree : Tree) (base : List Sparse.NumericTag)
    {item : Sparse.Item} (mem : item ∈ tree.encode base) :
    base <+: item.info.ancestors := by
  induction tree generalizing base with
  | empty => simp [Tree.encode] at mem
  | branch root sibling child ihSibling ihChild =>
    simp only [Tree.encode, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | mem | mem
    · exact List.prefix_refl _
    · exact ihSibling _ mem
    · exact (List.prefix_append _ _).trans (ihChild _ mem)

private theorem ancestor_realized (tree : Tree) (base : List Sparse.NumericTag)
    {item : Sparse.Item} (mem : item ∈ tree.encode base)
    (parents : List Sparse.NumericTag) (tag : Sparse.NumericTag) (rest : List Sparse.NumericTag)
    (split : item.info.ancestors = parents ++ tag :: rest)
    (outside : base.length ≤ parents.length) :
    ∃ parent ∈ tree.encode base, parent.info.tag = tag ∧ parent.info.ancestors = parents := by
  induction tree generalizing base with
  | empty => simp [Tree.encode] at mem
  | branch root sibling child ihSibling ihChild =>
    simp only [Tree.encode, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | mem | mem
    · have h := congrArg List.length split
      simp [Item.encode] at h
      omega
    · obtain ⟨parent, here, tagEq, ancestors⟩ := ihSibling _ mem outside
      exact ⟨parent, by simp [Tree.encode, here], tagEq, ancestors⟩
    · by_cases extended : (base ++ [root.tag]).length ≤ parents.length
      · obtain ⟨parent, here, tagEq, ancestors⟩ := ihChild _ mem extended
        exact ⟨parent, by simp [Tree.encode, here], tagEq, ancestors⟩
      · have lengthEq : base.length = parents.length := by simp at extended; omega
        have pre := ancestor_of_mem child (base ++ [root.tag]) mem
        rw [split] at pre
        obtain ⟨rest', eq⟩ := pre
        have eq' : base ++ root.tag :: rest' = parents ++ tag :: rest := by
          simpa [List.append_assoc] using eq
        have both := (List.append_eq_append_iff_of_size_eq_left lengthEq).mp eq'
        exact ⟨root.encode base, by simp [Tree.encode], (List.cons.inj both.2).1, both.1⟩

private theorem eq_of_tag {items : Sparse.Tree}
    (unique : (items.map (fun item => item.info.tag)).Nodup)
    {a b : Sparse.Item} (ha : a ∈ items) (hb : b ∈ items) (same : a.info.tag = b.info.tag) :
    a = b := by
  induction items with
  | nil => simp at ha
  | cons head tail ih =>
    simp only [List.mem_cons] at ha hb
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at unique
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact False.elim (unique.1 ⟨b, hb, same.symm⟩)
    · exact False.elim (unique.1 ⟨a, ha, same⟩)
    · exact ih unique.2 ha hb


private def hasStrictPair (parent via : Sparse.NumericTag) : Tree → Bool
  | .empty => false
  | .branch item sibling child =>
    (item.tag == parent && child.contains via) ||
      hasStrictPair parent via sibling || hasStrictPair parent via child

private theorem strict_parent_check (parent via : Sparse.NumericTag) (tree : Tree)
    (unique : tree.uniqueTags) :
    tree.strictParent parent via = (!tree.contains parent || hasStrictPair parent via tree) := by
  induction tree with
  | empty => rfl
  | branch item sibling child ihSibling ihChild =>
    simp only [Tree.uniqueTags, Tree.encode, List.map_cons, List.map_append,
      List.nodup_cons, List.mem_append, List.nodup_append] at unique
    rw [encode_tags child ([] ++ [item.tag])] at unique
    rw [Tree.strictParent, ihSibling unique.2.1, ihChild unique.2.2.1]
    have disjoint : sibling.contains parent = true → child.contains parent = false := by
      rw [contains_iff sibling [], Bool.eq_false_iff]
      intro hs hc
      exact unique.2.2.2 _ hs _ ((contains_iff child [] _).1 hc) rfl
    have root : item.tag = parent → sibling.contains parent = false ∧
        child.contains parent = false := by
      rintro rfl
      simpa [Bool.eq_false_iff, contains_iff sibling [], contains_iff child [], Item.encode] using unique.1
    have missing (t : Tree) : t.contains parent = false → hasStrictPair parent via t = false := by
      induction t with
      | empty => simp [hasStrictPair]
      | branch i s c ihs ihc =>
        simp only [Tree.contains, Bool.or_eq_false_iff]
        intro h
        simp [hasStrictPair, h.1.1, ihs h.1.2, ihc h.2]
    by_cases eq : item.tag = parent
    · obtain ⟨hs, hc⟩ := root eq
      simp [Tree.contains, hasStrictPair, eq, hs, hc, missing _ hs, missing _ hc]
    · have neq : (item.tag == parent) = false := by simpa using eq
      cases hs : sibling.contains parent
      · simp [Tree.contains, hasStrictPair, neq, hs, missing _ hs]
      · have hc := disjoint hs
        simp [Tree.contains, hasStrictPair, neq, hs, hc, missing _ hc]

private theorem has_pair_iff (tree : Tree) (ancestors : List Sparse.NumericTag)
    (parent via : Sparse.NumericTag) :
    hasStrictPair parent via tree = true ↔
      ∃ item ∈ tree.encode ancestors,
        item.info.tag = via ∧ parent ∈ item.info.ancestors.drop ancestors.length := by
  induction tree generalizing ancestors with
  | empty => simp [hasStrictPair, Tree.encode]
  | branch root sibling child ihSibling ihChild =>
    have dropped {i : Sparse.Item} (mem : i ∈ child.encode (ancestors ++ [root.tag])) :
        i.info.ancestors.drop ancestors.length =
          root.tag :: i.info.ancestors.drop (ancestors ++ [root.tag]).length := by
      obtain ⟨extra, eq⟩ := ancestor_of_mem child _ mem
      rw [← eq]
      simp [List.append_assoc]
    simp only [hasStrictPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      ihSibling ancestors, ihChild (ancestors ++ [root.tag]),
      contains_iff child (ancestors ++ [root.tag]) via, List.mem_map, Tree.encode,
      List.mem_cons, List.mem_append]
    constructor
    · rintro ((⟨rfl, i, mem, tag⟩ | ⟨i, mem, tag, anc⟩) | ⟨i, mem, tag, anc⟩)
      · exact ⟨i, Or.inr (Or.inr mem), tag, by simp [dropped mem]⟩
      · exact ⟨i, Or.inr (Or.inl mem), tag, anc⟩
      · exact ⟨i, Or.inr (Or.inr mem), tag, by rw [dropped mem]; exact List.mem_cons_of_mem _ anc⟩
    · rintro ⟨i, rfl | mem | mem, tag, anc⟩
      · simp [Item.encode] at anc
      · exact Or.inl (Or.inr ⟨i, mem, tag, anc⟩)
      · rw [dropped mem, List.mem_cons] at anc
        rcases anc with eq | anc
        · exact Or.inl (Or.inl ⟨eq.symm, i, mem, tag⟩)
        · exact Or.inr ⟨i, mem, tag, anc⟩

private theorem strict_parent_iff (tree : Tree) (unique : tree.uniqueTags)
    {parent via : Sparse.Item} (hp : parent ∈ tree.encode []) (hv : via ∈ tree.encode []) :
    tree.strictParent parent.info.tag via.info.tag = true ↔
      parent.info.tag ∈ via.info.ancestors := by
  have present := (contains_iff tree [] _).2 (List.mem_map_of_mem hp)
  rw [strict_parent_check _ _ _ unique, present]
  simp only [Bool.not_true, Bool.false_or, has_pair_iff tree [], List.length_nil, List.drop_zero]
  constructor
  · rintro ⟨i, hi, tag, anc⟩
    rwa [eq_of_tag unique hi hv tag] at anc
  · exact fun anc => ⟨via, hv, rfl, anc⟩


private theorem path_prefix_iff (tree : Tree) (unique : tree.uniqueTags)
    {parent via : Sparse.Item} (hp : parent ∈ tree.encode []) (hv : via ∈ tree.encode []) :
    parent.info.path <+: via.info.path ↔
      parent.info.tag = via.info.tag ∨ parent.info.tag ∈ via.info.ancestors := by
  constructor
  · intro h
    have tagMem : parent.info.tag ∈ via.info.path :=
      h.mem (by simp [Sparse.ItemInfo.path])
    simpa [Sparse.ItemInfo.path, or_comm] using tagMem
  · rintro (same | anc)
    · rw [eq_of_tag unique hp hv same]
      exact List.prefix_refl _
    · obtain ⟨left, right, ancestry⟩ := List.mem_iff_append.mp anc
      obtain ⟨other, ho, tagEq, ancestors⟩ :=
        ancestor_realized tree [] hv left _ right ancestry (Nat.zero_le _)
      have same := eq_of_tag unique hp ho tagEq.symm
      exact ⟨right ++ [via.info.tag], by
        rw [same]
        simp [Sparse.ItemInfo.path, ancestry, tagEq, ancestors, List.append_assoc]⟩

private theorem read_local (tree : Tree) (unique : tree.uniqueTags)
    {node via : Sparse.Item} (hn : node ∈ tree.encode []) (hv : via ∈ tree.encode []) :
    tree.localRead via.info.tag node.info.tag =
      (accessRelation node.info.path via.info.path).isLocal := by
  apply Bool.eq_iff_iff.mpr
  rw [accessRelation_isLocal_iff, path_prefix_iff tree unique hn hv]
  simp only [Tree.localRead, Bool.or_eq_true, beq_iff_eq, strict_parent_iff tree unique hn hv]
  exact or_congr eq_comm Iff.rfl

private theorem tag_path_of_mem (tree : Tree) (unique : tree.uniqueTags)
    {via : Sparse.Item} (hv : via ∈ tree.encode []) :
    Sparse.tagPath ((tree.encode []).map Sparse.Item.info) via.info.tag = via.info.path := by
  let infos := (tree.encode []).map Sparse.Item.info
  have found : (infos.find? (fun info => info.tag == via.info.tag)).isSome :=
    List.find?_isSome.mpr ⟨via.info, List.mem_map_of_mem hv, beq_self_eq_true _⟩
  cases lookup : infos.find? (fun info => info.tag == via.info.tag) with
  | none => simp [lookup] at found
  | some info =>
    obtain ⟨item, mem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some lookup)
    have foundTag : (item.info.tag == via.info.tag) = true := List.find?_some (p := fun info : Sparse.ItemInfo => info.tag == via.info.tag) lookup
    have eqTag := beq_iff_eq.mp foundTag
    have eq := eq_of_tag unique mem hv eqTag
    change ((infos.find? _).map Sparse.ItemInfo.path).getD _ = _
    rw [lookup]
    simp [eq]

private theorem read_item_encode (item : Item) (ancestors : List Sparse.NumericTag)
    (calls : List CallId) (localAccess : Bool) (via : Tag) (p : Sparse.Place)
    (localEq : localAccess = (accessRelation (item.encode ancestors).info.path via).isLocal) :
    (item.read localAccess (protectorActive calls item.protector) p.location.2 p.size).map
        (fun next => next.encode ancestors) =
      (item.encode ancestors).read calls via p.offsets := by
  have same (entry : Option LazyPermission) :
      applyAccessPerm .read (if localAccess then .self else .cousin)
          (protectorActive calls item.protector) (entry.getD ⟨.lazy, item.defaultPerm⟩) =
        applyAccessPerm .read (accessRelation (item.encode ancestors).info.path via)
          (protectorActive calls item.protector) (entry.getD ⟨.lazy, item.defaultPerm⟩) := by
    rw [localEq]
    cases accessRelation (item.encode ancestors).info.path via <;> rfl
  simp only [Item.read, mem_apply_locs _ p, same, Sparse.Item.read, Sparse.Item.readAt,
    Sparse.Item.effective, Item.encode]
  split <;> simp_all [Bind.bind, Option.bind]

private theorem read_item_tag (item next : Item) (localAccess isProtected : Bool)
    (off : Int) (size : Nat) (read : item.read localAccess isProtected off size = some next) :
    next.tag = item.tag := by
  unfold Item.read at read
  cases update : memApplyLocs (fun entry =>
    applyAccessPerm .read (if localAccess then .self else .cousin) isProtected
      (entry.getD ⟨.lazy, item.defaultPerm⟩)) off size item.entries <;>
    simp [Bind.bind, Option.bind, Pure.pure, update] at read
  subst next
  rfl

private theorem map_access_encode (tree : Tree) (ancestors : List Sparse.NumericTag)
    (f : Item → Option Item) (g : Sparse.Item → Option Sparse.Item)
    (tags : ∀ i j, f i = some j → j.tag = i.tag)
    (agree : ∀ i parents, i.encode parents ∈ tree.encode ancestors →
      (f i).map (fun j => j.encode parents) = g (i.encode parents)) :
    (tree.mapAccess f).map (Tree.encode ancestors) = (tree.encode ancestors).mapM g := by
  induction tree generalizing ancestors with
  | empty => rfl
  | branch item sibling child ihSibling ihChild =>
    have atRoot := agree item ancestors (by simp [Tree.encode])
    have inSibling := ihSibling ancestors (fun i pre mem => agree i pre (by simp [Tree.encode, mem]))
    have inChild := ihChild (ancestors ++ [item.tag])
      (fun i pre mem => agree i pre (by simp [Tree.encode, mem]))
    simp only [Tree.mapAccess, Tree.encode, List.mapM_cons, List.mapM_append, ← atRoot, ← inSibling,
      ← inChild]
    cases h : f item with
    | none => rfl
    | some next =>
      have tag := tags item next h
      cases sibling.mapAccess f <;> cases child.mapAccess f <;>
        simp [Bind.bind, Option.bind, Pure.pure, Tree.encode, tag]

private theorem read_tree_encode (tree : Tree) (unique : tree.uniqueTags)
    (calls : List CallId) (p : Sparse.Place) (present : tree.contains p.tag = true) :
    (tree.read calls p.tag p.location.2 p.size).map (Tree.encode []) =
      (tree.encode []).mapM (fun item =>
        item.read calls (Sparse.tagPath ((tree.encode []).map Sparse.Item.info) p.tag) p.offsets) := by
  obtain ⟨via, hv, tag⟩ := List.mem_map.mp ((contains_iff tree [] _).1 present)
  rw [← tag, tag_path_of_mem tree unique hv]
  apply map_access_encode
  · exact fun i j h => read_item_tag i j _ _ _ _ h
  · intro i pre mem
    exact read_item_encode i pre calls _ _ p (read_local tree unique mem hv)

theorem read_blocks (blocks : Blocks) (calls : List CallId) (p : Sparse.Place)
    (unique : ∀ tree, blocks p.location.1 = some tree → tree.uniqueTags) :
    blocks.encode.read calls p =
      if blocks.contains p.location.1 p.tag then
        (blocks.applyWithin p.location.1
          (fun tree => tree.read calls p.tag p.location.2 p.size)).map Blocks.encode
      else none := by
  cases lookup : blocks p.location.1 with
  | none => simp [Sparse.Blocks.read, Blocks.encode, Blocks.contains, lookup, Bind.bind, Option.bind]
  | some tree =>
    have tags : ((tree.encode []).map Sparse.Item.info).any (fun info => info.tag == p.tag) =
        tree.contains p.tag := by
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true, contains_iff tree [] p.tag]
      simp only [List.mem_map, beq_iff_eq]
      exact ⟨fun ⟨_, ⟨item, hi, rfl⟩, tag⟩ => ⟨item, hi, tag⟩,
        fun ⟨item, hi, tag⟩ => ⟨item.info, ⟨item, hi, rfl⟩, tag⟩⟩
    have atBlock : blocks.contains p.location.1 p.tag = tree.contains p.tag := by
      simp [Blocks.contains, lookup]
    unfold Sparse.Blocks.read
    have encodedLookup : blocks.encode p.location.1 = some (tree.encode []) := by
      simp [Blocks.encode, lookup]
    rw [encodedLookup, atBlock]
    simp only [Bind.bind, Option.bind, tags]
    split
    · rename_i present
      rw [← read_tree_encode tree (unique tree lookup) calls p present]
      unfold Blocks.applyWithin
      rw [lookup]
      simp only [Bind.bind, Option.bind]
      cases tree.read calls p.tag p.location.2 p.size with
      | none => simp
      | some next =>
        simp only [Option.map_some, Pure.pure, Option.some.injEq]
        funext b
        by_cases eq : b = p.location.1 <;> simp [eq, Source.Frozen.insert, Blocks.encode]
    · rfl


theorem base_step_iff (s : State) (unique : s.uniqueTags)
    (e e' : Expr) (next : Sparse.State) (spawned : List Expr) :
    (∃ post, post.encode = next ∧ BaseStep e s e' post spawned) ↔
      CopyBindHead e s.encode e' next spawned := by
  constructor
  · rintro ⟨post, rfl, step⟩
    cases step with
    | headPure step =>
      cases step with
      | letPS result substEq =>
        cases substEq
        exact .bind result
    | headImpure expr bor =>
      cases expr with
      | @copyBS b off tag size value heap =>
        cases bor with
        | copyIS present applied sizeNe =>
          have access := read_blocks s.blocks s.calls ⟨(b, off), tag, size⟩ (unique b)
          change s.blocks.encode.read s.calls ⟨(b, off), tag, size⟩ =
            (if s.blocks.contains b tag then
              (s.blocks.applyWithin b fun tree => tree.read s.calls tag off size).map Blocks.encode
            else none) at access
          rw [ite_eq_left present, applied] at access
          exact .copyPositive sizeNe heap access
        | zeroCopyIS sizeZero =>
          exact .copyZero sizeZero heap
  · intro step
    cases step with
    | @copyPositive p value _ blocks sizeNe heap read =>
      have access := read_blocks s.blocks s.calls p (unique p.location.1)
      change s.blocks.encode.read s.calls p = some blocks at read
      rw [read] at access
      split at access
      · rename_i present
        cases applied : s.blocks.applyWithin p.location.1
            (fun tree => tree.read s.calls p.tag p.location.2 p.size) with
        | none => simp [applied] at access
        | some raw =>
          have eq : raw.encode = blocks := by simpa [applied, eq_comm] using access
          refine ⟨{ s with blocks := raw }, ?_, ?_⟩
          · change {s.encode with blocks := raw.encode} = _
            rw [eq]
          · cases p with
            | mk location tag size =>
              cases location
              exact .headImpure (.copyBS heap) (.copyIS present applied sizeNe)
      · cases access
    | copyZero sizeZero heap =>
      rename_i p _
      rcases p with ⟨⟨block, off⟩, tag, size⟩
      exact ⟨s, rfl, .headImpure (.copyBS heap) (.zeroCopyIS sizeZero)⟩
    | bind result =>
      exact ⟨s, rfl, .headPure (.letPS result rfl)⟩

theorem encoded_head_iff (s : State) (unique : s.uniqueTags)
    (e e' : Expr) (next : Sparse.State) (spawned : List Expr) :
    EncodedHead e s.encode e' next spawned ↔
      ∃ post, post.encode = next ∧ BaseStep e s e' post spawned := by
  constructor
  · rintro (⟨pre, post, valid, same, eq, step⟩ | ⟨absent, _⟩)
    · apply (base_step_iff s unique e e' next spawned).mpr
      rw [← same]
      exact (base_step_iff pre valid e e' next spawned).mp ⟨post, eq, step⟩
    · exact False.elim (absent ⟨s, unique, rfl⟩)
  · rintro ⟨post, eq, step⟩
    exact Or.inl ⟨s, post, unique, rfl, eq, step⟩

theorem encoded_head_bounds : HeadBounds EncodedHead := by
  constructor
  · intro e s e' next spawned step
    by_cases represented : ∃ pre : State, pre.uniqueTags ∧ pre.encode = s
    · obtain ⟨pre, unique, rfl⟩ := represented
      exact (encoded_head_iff pre unique e e' next spawned).mpr
        ((base_step_iff pre unique e e' next spawned).mpr step)
    · exact Or.inr ⟨represented, step⟩
  · rintro e s e' next spawned (⟨pre, post, unique, rfl, eq, step⟩ | ⟨_, step⟩)
    · exact Or.inl ((base_step_iff pre unique e e' next spawned).mp ⟨post, eq, step⟩)
    · exact Or.inl step


private theorem raw_block {s : State} {b : Block} {items : Sparse.Tree}
    (lookup : s.encode.blocks b = some items) :
    ∃ tree, s.blocks b = some tree ∧ tree.encode [] = items := by
  change Option.map (Tree.encode []) (s.blocks b) = some items at lookup
  cases h : s.blocks b <;> simp_all

private theorem copy_bind_layout {s next : Sparse.State} {e e' : Expr} {spawned : List Expr}
    (step : CopyBindHead e s e' next spawned) : next.blocks.layout = s.blocks.layout := by
  cases step with
  | copyPositive _ _ read => exact Sparse.Blocks.read_preserves_layout _ _ _ _ read
  | copyZero => rfl
  | bind => rfl

theorem base_step_preserves_unique_tags {s post : State} (unique : s.uniqueTags)
    {e e' : Expr} {spawned : List Expr} (step : BaseStep e s e' post spawned) :
    post.uniqueTags := by
  have checked := (base_step_iff s unique e e' post.encode spawned).mp ⟨post, rfl, step⟩
  have layout := copy_bind_layout checked
  intro b tree lookup
  have postLayout : post.encode.blocks.layout b = some ((tree.encode []).map Sparse.Item.info) := by
    simp [State.encode, Blocks.encode, Sparse.Blocks.layout, lookup]
  rw [layout] at postLayout
  cases hb : s.blocks b with
  | none => simp [State.encode, Blocks.encode, Sparse.Blocks.layout, hb] at postLayout
  | some original =>
    have infos : (original.encode []).map Sparse.Item.info = (tree.encode []).map Sparse.Item.info := by
      simpa [State.encode, Blocks.encode, Sparse.Blocks.layout, hb] using postLayout
    have tags := congrArg (List.map Sparse.ItemInfo.tag) infos
    simp only [List.map_map, Function.comp_def] at tags
    unfold Tree.uniqueTags
    rw [← tags]
    exact unique b original hb

private theorem raw_item (tree : Tree) (ancestors : List Sparse.NumericTag)
    {item : Sparse.Item} (mem : item ∈ tree.encode ancestors) :
    ∃ raw ∈ tree.items, ∃ parents, raw.encode parents = item := by
  induction tree generalizing ancestors with
  | empty => simp [Tree.encode] at mem
  | branch node sibling child ihSibling ihChild =>
    simp only [Tree.encode, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | mem | mem
    · exact ⟨node, by simp [Tree.items], ancestors, rfl⟩
    · obtain ⟨raw, here, parents, rfl⟩ := ihSibling _ mem
      exact ⟨raw, by simp [Tree.items, here], parents, rfl⟩
    · obtain ⟨raw, here, parents, rfl⟩ := ihChild _ mem
      exact ⟨raw, by simp [Tree.items, here], parents, rfl⟩

private theorem parent_child_of (tree : Tree) (unique : tree.uniqueTags)
    {parent child : Sparse.Item} (hp : parent ∈ tree.encode []) (hc : child ∈ tree.encode [])
    (rel : childOrSelf parent child) :
    tree.parentChild parent.info.tag child.info.tag = true := by
  rcases rel with rfl | anc
  · simp [Tree.parentChild]
  · simp [Tree.parentChild, (strict_parent_iff tree unique hp hc).2 anc]

private theorem prefixes_of_cousins {a b : Tag} (rel : accessRelation a b = .cousin) :
    ¬ a <+: b ∧ ¬ b <+: a := by
  unfold accessRelation at rel
  split at rel
  · contradiction
  split at rel
  · contradiction
  split at rel
  · contradiction
  rename_i na nb
  exact ⟨fun p => na (List.isPrefixOf_iff_prefix.mpr p), fun p => nb (List.isPrefixOf_iff_prefix.mpr p)⟩

private theorem parent_child_false (tree : Tree) (unique : tree.uniqueTags)
    {parent child : Sparse.Item} (hp : parent ∈ tree.encode []) (hc : child ∈ tree.encode [])
    (noPrefix : ¬ parent.info.path <+: child.info.path) :
    tree.parentChild parent.info.tag child.info.tag = false := by
  rw [Bool.eq_false_iff, Tree.parentChild]
  simp only [ne_eq, Bool.or_eq_true, beq_iff_eq, strict_parent_iff tree unique hp hc]
  exact fun rel => noPrefix ((path_prefix_iff tree unique hp hc).mpr rel)

private theorem root_metadata (tree : Tree) (heap : Sparse.Heap) (b : Block)
    (wf : tree.rootCompatible heap b) :
    ∃ root ∈ tree.encode [], root.info.ancestors = [] ∧ root.info.protector = none ∧
      root.info.defaultPerm = .disabled ∧
      ∀ item ∈ tree.encode [], item = root ∨ root.info.tag ∈ item.info.ancestors := by
  cases tree with
  | empty => cases wf
  | branch raw sibling child =>
    obtain ⟨rfl, prot, defaultPerm, _⟩ := wf
    refine ⟨raw.encode [], by simp [Tree.encode], rfl, prot, defaultPerm, ?_⟩
    intro item mem
    simp only [Tree.encode, List.nil_append, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact Or.inl rfl
    · exact Or.inr ((ancestor_of_mem child [raw.tag] mem).mem (by simp [Item.encode]))

private theorem metadata_valid (s : State) (wf : Frozen.StateWF s) :
    Sparse.MetadataValid s.encode.blocks.layout s.encode.heap s.encode.calls
      s.encode.nextTag s.encode.nextCall := by
  refine ⟨?_, wf.heapFinite, wf.callsUnique, wf.callsFresh, ?_, ?_, ?_⟩
  · obtain ⟨keys, covers⟩ := wf.blocksFinite
    refine ⟨keys, fun b present => covers b ?_⟩
    intro missing
    exact present (by simp [State.encode, Blocks.encode, Sparse.Blocks.layout, missing])
  · intro b infos lookup
    cases atBlock : s.blocks b with
    | none => simp [State.encode, Blocks.encode, Sparse.Blocks.layout, atBlock] at lookup
    | some tree =>
      have infosEq : (tree.encode []).map Sparse.Item.info = infos := by
        simpa [State.encode, Blocks.encode, Sparse.Blocks.layout, atBlock] using lookup
      subst infos
      refine ⟨wf.positiveBlocks b tree atBlock, ?_, ?_, ?_⟩
      · simpa only [List.map_map, Function.comp_def, Tree.uniqueTags] using wf.uniqueTags b tree atBlock
      · obtain ⟨root, hr, anc, prot, perm, all⟩ := root_metadata tree s.heap b (wf.root b tree atBlock)
        refine ⟨root.info, List.mem_map_of_mem hr, anc, prot, perm, ?_⟩
        intro info mem
        obtain ⟨item, hi, rfl⟩ := List.mem_map.mp mem
        exact (all item hi).imp (congrArg Sparse.Item.info) id
      · intro info mem
        obtain ⟨item, hi, rfl⟩ := List.mem_map.mp mem
        obtain ⟨raw, rawMem, pre, rfl⟩ := raw_item tree [] hi
        have localWF := wf.items b tree atBlock raw rawMem
        refine ⟨localWF.tagFresh, localWF.protectorFresh, ?_⟩
        intro parents parent rest eq
        obtain ⟨ancestor, ha, tag, ancestry⟩ :=
          ancestor_realized tree [] hi parents parent rest eq (Nat.zero_le _)
        exact ⟨ancestor.info, List.mem_map_of_mem ha, tag, ancestry⟩
  · intro b c xs ys i j lookupB lookupC hi hj eq
    have present {block : Block} {infos : List Sparse.ItemInfo} {info : Sparse.ItemInfo}
        (lookup : s.encode.blocks.layout block = some infos) (mem : info ∈ infos) :
        s.blocks.contains block info.tag = true := by
      cases atBlock : s.blocks block with
      | none => simp [State.encode, Sparse.Blocks.layout, Blocks.encode, atBlock] at lookup
      | some tree =>
        have infoEq : (tree.encode []).map Sparse.Item.info = infos := by
          simpa [State.encode, Sparse.Blocks.layout, Blocks.encode, atBlock] using lookup
        rw [← infoEq] at mem
        obtain ⟨item, here, rfl⟩ := List.mem_map.mp mem
        simpa [Blocks.contains, atBlock] using
          (contains_iff tree [] item.info.tag).2 (List.mem_map_of_mem here)
    exact wf.tagsUnique b c i.tag (present lookupB hi) (eq ▸ present lookupC hj)
  · intro b
    have blocks : (s.encode.blocks.layout b).isSome = (s.blocks b).isSome := by
      cases h : s.blocks b <;> simp [State.encode, Sparse.Blocks.layout, Blocks.encode, h]
    rw [blocks]
    exact wf.sameBlocks b

theorem state_wf_encode (s : State) (wf : Frozen.StateWF s) : Source.StateWF s.encode := by
  refine ⟨⟨metadata_valid s wf, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro b items lookup item mem
    obtain ⟨tree, atBlock, rfl⟩ := raw_block lookup
    obtain ⟨raw, rawMem, pre, rfl⟩ := raw_item tree [] mem
    have valid := wf.items b tree atBlock raw rawMem
    exact ⟨valid.entriesFinite, valid.defaultValid, valid.reservedIM, valid.initialized, valid.reachable⟩
  · intro b items lookup root mem anc
    obtain ⟨tree, atBlock, rfl⟩ := raw_block lookup
    have valid := wf.root b tree atBlock
    cases tree with
    | empty => cases valid
    | branch raw sibling child =>
      obtain ⟨rfl, _, _, entries⟩ := valid
      simp only [Tree.encode, List.nil_append, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact entries
      · have pre := ancestor_of_mem child [raw.tag] mem
        rw [anc] at pre
        exact False.elim (by simpa using pre.length_le)
  · intro b items lookup parent hp child hc rel
    obtain ⟨tree, atBlock, rfl⟩ := raw_block lookup
    have related := parent_child_of tree (wf.uniqueTags b tree atBlock) hp hc rel
    obtain ⟨p, pm, pa, rfl⟩ := raw_item tree [] hp
    obtain ⟨c, cm, ca, rfl⟩ := raw_item tree [] hc
    exact wf.moreInit b tree atBlock p pm c cm related
  · intro b items lookup parent hp child hc rel
    obtain ⟨tree, atBlock, rfl⟩ := raw_block lookup
    have related := parent_child_of tree (wf.uniqueTags b tree atBlock) hp hc rel
    obtain ⟨p, pm, pa, rfl⟩ := raw_item tree [] hp
    obtain ⟨c, cm, ca, rfl⟩ := raw_item tree [] hc
    exact wf.moreActive b tree atBlock p pm c cm related
  · intro b items lookup parent hp child hc rel
    obtain ⟨tree, atBlock, rfl⟩ := raw_block lookup
    have related := parent_child_of tree (wf.uniqueTags b tree atBlock) hp hc rel
    obtain ⟨p, pm, pa, rfl⟩ := raw_item tree [] hp
    obtain ⟨c, cm, ca, rfl⟩ := raw_item tree [] hc
    exact wf.protectedParents b tree atBlock p pm c cm related
  · intro b items lookup first hf second ht rel
    obtain ⟨tree, atBlock, rfl⟩ := raw_block lookup
    have unique := wf.uniqueTags b tree atBlock
    obtain ⟨noFirst, noSecond⟩ := prefixes_of_cousins rel
    have forward := parent_child_false tree unique hf ht noFirst
    have backward := parent_child_false tree unique ht hf noSecond
    obtain ⟨f, fm, fa, rfl⟩ := raw_item tree [] hf
    obtain ⟨t, tm, ta, rfl⟩ := raw_item tree [] ht
    exact wf.noActiveCousins b tree atBlock f fm t tm forward backward

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source.Frozen
