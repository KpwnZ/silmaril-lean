module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry

-- The sparse retag at an incoming root and its state invariants.

private theorem layout_at {s : Sparse.State} {b : Block} {tree : Sparse.Tree}
    (lookup : s.blocks b = some tree) : s.blocks.layout b = some (tree.map Sparse.Item.info) := by
  simp [Sparse.Blocks.layout, lookup]

private theorem older {s : Sparse.State} (wf : Source.StateWF s)
    {b : Block} {tree : Sparse.Tree} (lookup : s.blocks b = some tree) {item : Sparse.Item}
    (mem : item ∈ tree) : item.info.tag < s.nextTag :=
  ((wf.metadata.treeValid _ _ (layout_at lookup)).2.2.2 item.info (List.mem_map_of_mem mem)).1

private theorem root_info {s : Sparse.State} (wf : Source.StateWF s)
    {b : Block} {item : Sparse.Item} (lookup : s.blocks b = some [item]) :
    item.info.ancestors = [] ∧ item.info.protector = none ∧ item.info.defaultPerm = .disabled := by
  obtain ⟨root, mem, ha, hp, hd, _⟩ := (wf.metadata.treeValid _ _ (layout_at lookup)).2.2.1
  have eq : root = item.info := by simpa using mem
  subst root
  exact ⟨ha, hp, hd⟩

private theorem root_entry {s : Sparse.State} (wf : Source.StateWF s) {loc : Location}
    {item : Sparse.Item} (lookup : s.blocks loc.1 = some [item])
    (allocated : (s.heap loc).isSome = true) :
    item.entries loc.2 = some ⟨.initialized, .active⟩ := by
  have h := wf.roots _ _ lookup item (by simp) (root_info wf lookup).1 loc.2
  obtain ⟨value, hv⟩ := Option.isSome_iff_exists.mp allocated
  cases entry : item.entries loc.2 with
  | none => simp [entry, hv] at h
  | some p =>
    cases p with
    | mk init perm => cases init <;> cases perm <;> simp_all

private theorem materialized {item : Sparse.Item} {calls : List CallId} {via : Tag} {off : Int}
    {value : LazyPermission} (access : item.readAt calls via off = some value) :
    item.read calls via [off] =
      some { item with entries := fun o => if o = off then some value else item.entries o } := by
  simp only [Sparse.Item.read, List.all_cons, List.all_nil, Bool.and_true, access, Option.isSome_some,
    ↓reduceIte, List.mem_singleton]
  congr 2
  funext o
  split
  · rename_i eq
    subst o
    exact access
  · rfl

private def reservedChild (parent : Tag) (fresh : Sparse.NumericTag) (call : CallId)
    (off : Int) : Sparse.Item :=
  { newChild parent fresh call with
    entries := fun o => if o = off then some ⟨.initialized, .reserved false⟩ else none }

private def retagged (s : Sparse.State) (loc : Location) (root : Sparse.Item) (call : CallId) :
    Sparse.State :=
  { s with
    blocks := replaceBlock s.blocks loc.1 [root, reservedChild root.info.path s.nextTag call loc.2]
    nextTag := s.nextTag + 1 }

private theorem root_read (root : Sparse.Item) (calls : List CallId) {via : Tag}
    {off : Int} (prot : root.info.protector = none)
    (entry : root.entries off = some ⟨.initialized, .active⟩)
    (localAccess : (accessRelation root.info.path via).isLocal = true) :
    root.read calls via [off] = some root := by
  have access : root.readAt calls via off = some ⟨.initialized, .active⟩ := by
    simp [Sparse.Item.readAt, prot, protectorActive, Sparse.Item.effective, entry, localAccess,
      applyAccessPerm, applyAccessPermInner, afterAccessInit]
  have same : (fun o => if o = off then some ⟨.initialized, .active⟩ else root.entries o) =
      root.entries := by
    funext o
    by_cases eq : o = off <;> simp [eq, entry]
  rw [materialized access, same]

private theorem retag_root {s : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {call : CallId} {root : Sparse.Item} (wf : Source.StateWF s)
    (live : call ∈ s.calls) (allocated : (s.heap loc).isSome = true)
    (lookup : s.blocks loc.1 = some [root]) (tag : root.info.tag = old) :
    retag s loc old call = some (retagged s loc root call) := by
  have fresh : old ≠ s.nextTag := Nat.ne_of_lt (tag ▸ older wf lookup (by simp))
  have active := root_entry wf lookup allocated
  have info := root_info wf lookup
  let child := newChild root.info.path s.nextTag call
  have selfRead : child.readAt s.calls child.info.path loc.2 = some ⟨.initialized, .reserved false⟩ := by
    simp [child, newChild, Sparse.Item.readAt, accessRelation, Sparse.Item.effective,
      applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal]
  have readChild : child.read s.calls child.info.path [loc.2] =
      some (reservedChild root.info.path s.nextTag call loc.2) :=
    materialized selfRead
  have rootLocal : (accessRelation root.info.path child.info.path).isLocal = true := by
    have ne : root.info.path ≠ child.info.path := by
      intro eq
      have len := congrArg List.length eq
      simp [child, newChild, Sparse.ItemInfo.path] at len
    have pref : root.info.path <+: child.info.path := List.prefix_append _ _
    simp [accessRelation, ne, pref, Relation.isLocal]
  have readRoot := root_read root s.calls info.2.1 active rootLocal
  have childTag : child.info.tag = s.nextTag := rfl
  have rootNe : root.info.tag ≠ s.nextTag := Nat.ne_of_lt (older wf lookup (by simp))
  have readBlocks : (replaceBlock s.blocks loc.1 [root, child]).read s.calls ⟨loc, s.nextTag, 1⟩ =
      some (retagged s loc root call).blocks := by
    simp [Sparse.Blocks.read, Sparse.tagPath, replaceBlock, childTag, Sparse.Place.offsets,
      List.range_succ, List.mapM_cons, readChild, readRoot, retagged, rootNe]
    funext b
    by_cases h : b = loc.1 <;> simp [replaceBlock, h]
  have run : (replaceBlock s.blocks loc.1 [root, newChild root.info.path s.nextTag call]).read
      s.calls ⟨loc, s.nextTag, 1⟩ = some (retagged s loc root call).blocks := readBlocks
  simp [retag, lookup, live, tag, fresh, run, insertChild, retagged]

private theorem child_valid (parent : Tag) (tag : Sparse.NumericTag) (call : CallId) (off : Int) :
    (reservedChild parent tag call off).Valid := by
  refine ⟨⟨[off], ?_⟩, by simp [reservedChild, newChild], ?_, ?_, ?_⟩
  · intro o present
    by_cases eq : o = off <;> simp_all [reservedChild]
  · intro o _
    by_cases eq : o = off <;> simp [reservedChild, newChild, Sparse.Item.effective, eq]
  · intro o p entry
    by_cases eq : o = off
    · have same : p = ⟨.initialized, .reserved false⟩ := by simpa [reservedChild, eq] using entry.symm
      subst p
      simp [LazyPermission.WellFormed]
    · simp [reservedChild, eq] at entry
  · intro o p entry _
    by_cases eq : o = off
    · have same : p = ⟨.initialized, .reserved false⟩ := by simpa [reservedChild, eq] using entry.symm
      subst p
      exact True.intro
    · simp [reservedChild, eq] at entry

private theorem child_init {parent : Tag} {tag : Sparse.NumericTag} {call : CallId} {off o : Int}
    (init : ((reservedChild parent tag call off).effective o).init = .initialized) : o = off := by
  by_cases eq : o = off
  · exact eq
  · simp [reservedChild, newChild, Sparse.Item.effective, eq] at init

private theorem retagged_wf {s : Sparse.State} {loc : Location} {root : Sparse.Item} {call : CallId}
    (wf : Source.StateWF s) (lookup : s.blocks loc.1 = some [root])
    (allocated : (s.heap loc).isSome = true) (live : call ∈ s.calls) :
    Source.StateWF (retagged s loc root call) := by
  let next := retagged s loc root call
  let child := reservedChild root.info.path s.nextTag call loc.2
  obtain ⟨rootAnc, rootProt, rootDefault⟩ := root_info wf lookup
  have parentPath : root.info.path = [root.info.tag] := by simp [Sparse.ItemInfo.path, rootAnc]
  have newAnc : child.info.ancestors = [root.info.tag] := parentPath
  have fresh := older wf lookup (show root ∈ [root] from by simp)
  have childTag : child.info.tag = s.nextTag := rfl
  have childPath : child.info.path = [root.info.tag, s.nextTag] := by
    simp [Sparse.ItemInfo.path, newAnc, childTag]
  have rootActive := root_entry wf lookup allocated
  have block_at : next.blocks loc.1 = some [root, child] := by simp [next, retagged, replaceBlock, child]
  have block_other {b : Block} (h : b ≠ loc.1) : next.blocks b = s.blocks b := by
    simp [next, retagged, replaceBlock, h]
  have atLayout := layout_at block_at
  have oldLayout {b : Block} (h : b ≠ loc.1) : next.blocks.layout b = s.blocks.layout b := by
    simp [Sparse.Blocks.layout, block_other h]
  have layout_existing {b : Block} {infos : List Sparse.ItemInfo} (h : next.blocks.layout b = some infos)
      {item : Sparse.ItemInfo} (mem : item ∈ infos) :
      (b = loc.1 ∧ item = child.info) ∨ ∃ previous, s.blocks.layout b = some previous ∧ item ∈ previous := by
    by_cases atLoc : b = loc.1
    · subst b
      rw [atLayout] at h
      have eq := Option.some.inj h
      subst infos
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact Or.inr ⟨_, layout_at lookup, by simp⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨infos, (oldLayout atLoc).symm.trans h, mem⟩
  have newTreeValid : ∀ item ∈ [root.info, child.info],
      item.tag < next.nextTag ∧
      (∀ p, item.protector = some p → p.call < next.nextCall) ∧
      (∀ parents parent rest, item.ancestors = parents ++ parent :: rest →
        ∃ ancestor ∈ [root.info, child.info], ancestor.tag = parent ∧ ancestor.ancestors = parents) := by
    intro item mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · refine ⟨Nat.lt_succ_of_lt fresh, ?_, ?_⟩
      · simp [rootProt]
      · intro parents parent rest ancestry
        simp [rootAnc] at ancestry
    · refine ⟨Nat.lt_succ_self _, ?_, ?_⟩
      · intro p hp
        have eq : p = ⟨call, .strong⟩ := (Option.some.inj hp).symm
        subst p
        exact wf.metadata.callsFresh call live
      · intro parents parent rest ancestry
        rw [newAnc] at ancestry
        cases parents with
        | nil =>
          simp at ancestry
          exact ⟨root.info, by simp, ancestry.1, rootAnc⟩
        | cons hd tl =>
          have len := congrArg List.length ancestry
          simp at len
  have layoutDomain (b : Block) : (next.blocks.layout b).isSome = (s.blocks.layout b).isSome := by
    by_cases h : b = loc.1
    · subst b
      rw [atLayout, layout_at lookup]
      rfl
    · rw [oldLayout h]
  have metadata : Sparse.MetadataValid next.blocks.layout next.heap next.calls next.nextTag next.nextCall := by
    refine { wf.metadata with blocksFinite := ?_, treeValid := ?_, tagsUnique := ?_, sameBlocks := ?_ }
    · obtain ⟨support, covers⟩ := wf.metadata.blocksFinite
      exact ⟨support, fun b present => covers b
        (Option.isSome_iff_ne_none.mp ((layoutDomain b) ▸ Option.isSome_iff_ne_none.mpr present))⟩
    · intro b infos hb
      by_cases atLoc : b = loc.1
      · subst b
        rw [atLayout] at hb
        have eq := Option.some.inj hb
        subst infos
        refine ⟨(wf.metadata.treeValid _ _ (layout_at lookup)).1, ?_, ?_, newTreeValid⟩
        · simp [childTag, Nat.ne_of_lt fresh]
        · refine ⟨root.info, by simp, rootAnc, rootProt, rootDefault, ?_⟩
          intro item mem
          change item ∈ [root.info, child.info] at mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (by simp [newAnc])
      · obtain ⟨positive, nd, rootSpec, oldItems⟩ :=
          wf.metadata.treeValid _ _ ((oldLayout atLoc).symm.trans hb)
        refine ⟨positive, nd, rootSpec, ?_⟩
        intro item mem
        obtain ⟨tagFresh, rest⟩ := oldItems item mem
        exact ⟨Nat.lt_succ_of_lt tagFresh, rest⟩
    · intro b c xs ys i j bx cy hi hj equal
      rcases layout_existing bx hi with ⟨rfl, rfl⟩ | ⟨prevB, hb, bi⟩ <;>
        rcases layout_existing cy hj with ⟨rfl, rfl⟩ | ⟨prevC, hc, ci⟩
      · rfl
      · have less := ((wf.metadata.treeValid _ _ hc).2.2.2 _ ci).1
        exact (Nat.ne_of_lt less equal.symm).elim
      · have less := ((wf.metadata.treeValid _ _ hb).2.2.2 _ bi).1
        exact (Nat.ne_of_lt less equal).elim
      · exact wf.metadata.tagsUnique _ _ _ _ _ _ hb hc bi ci equal
    · intro b
      rw [layoutDomain]
      exact wf.metadata.sameBlocks b
  have parentPair {a c : Sparse.Item} (ma : a ∈ [root, child]) (mc : c ∈ [root, child])
      (h : Source.childOrSelf a c) : a = c ∨ a = root ∧ c = child := by
    have ne : child ≠ root := fun eq => Nat.ne_of_lt fresh
      (congrArg (fun item : Sparse.Item => item.info.tag) eq).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mc
    rcases ma with rfl | rfl <;> rcases mc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases h with eq | mem
      · exact (ne eq).elim
      · simp [rootAnc] at mem
    · exact Or.inl rfl
  have lookup_cases {b : Block} {tree : Sparse.Tree} (hb : next.blocks b = some tree) :
      (b = loc.1 ∧ tree = [root, child]) ∨ (b ≠ loc.1 ∧ s.blocks b = some tree) := by
    by_cases eq : b = loc.1
    · subst b
      exact Or.inl ⟨rfl, Option.some.inj (hb.symm.trans block_at)⟩
    · exact Or.inr ⟨eq, (block_other eq).symm.trans hb⟩
  have reserved (off : Int) : (child.effective off).permission = .reserved false := by
    by_cases eq : off = loc.2 <;> simp [child, reservedChild, newChild, Sparse.Item.effective, eq]
  change Source.StateWF next
  refine {
    metadata := metadata
    items := ?_
    roots := ?_
    moreInit := ?_
    moreActive := ?_
    protectedParents := ?_
    noActiveCousins := ?_ }
  · intro b tree hb item mem
    rcases lookup_cases hb with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact wf.items _ _ lookup _ (by simp)
      · exact child_valid _ _ _ _
    · exact wf.items _ _ old item mem
  · intro b tree hb item mem rootPath
    rcases lookup_cases hb with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact wf.roots _ _ lookup _ (by simp) rootAnc
      · simp [newAnc] at rootPath
    · exact wf.roots _ _ old item mem rootPath
  · intro b tree hb a ma c mc parent off init
    rcases lookup_cases hb with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · rcases parentPair ma mc parent with rfl | ⟨rfl, rfl⟩
      · exact init
      · have atLoc := child_init init
        simp [atLoc, Sparse.Item.effective, rootActive]
    · exact wf.moreInit _ _ old a ma c mc parent off init
  · intro b tree hb a ma c mc parent off active
    rcases lookup_cases hb with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · rcases parentPair ma mc parent with rfl | ⟨rfl, rfl⟩
      · exact active
      · simp [reserved] at active
    · exact wf.moreActive _ _ old a ma c mc parent off active
  · intro b tree hb a ma c mc parent off init prot
    rcases lookup_cases hb with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · rcases parentPair ma mc parent with rfl | ⟨rfl, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mc
        rcases mc with rfl | rfl
        · simp [rootProt, protectorActive] at prot
        · simp [reserved]
      · have atLoc := child_init init
        simp [atLoc, Sparse.Item.effective, rootActive]
    · exact wf.protectedParents _ _ old a ma c mc parent off init prot
  · intro b tree hb a ma c mc cousin off init active
    rcases lookup_cases hb with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mc
      rcases ma with rfl | rfl <;> rcases mc with rfl | rfl <;>
        simp [accessRelation, parentPath, childPath] at cousin
    · exact wf.noActiveCousins _ _ old a ma c mc cousin off init active

private theorem root_permission {s : Sparse.State} {b : Block} {root : Sparse.Item}
    (wf : Source.StateWF s) (lookup : s.blocks b = some [root]) (off : Int) :
    root.effective off = if (s.heap (b, off)).isSome then ⟨.initialized, .active⟩ else ⟨.lazy, .disabled⟩ := by
  obtain ⟨ancestors, _, default⟩ := root_info wf lookup
  have spec := wf.roots _ _ lookup root (by simp) ancestors off
  cases entry : root.entries off with
  | none =>
    have absent : s.heap (b, off) = none := by simpa [entry] using spec
    simp [Sparse.Item.effective, entry, default, absent]
  | some p =>
    cases p with
    | mk init perm =>
      cases init <;> cases perm <;> simp [entry] at spec
      · simp [Sparse.Item.effective, entry, spec]
      · simp [Sparse.Item.effective, entry, Option.isSome_iff_ne_none, spec]

private theorem paired_roots {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State} {loc : Location} {call : CallId}
    {rt rs : Sparse.Item} (related : StateRel scalarRel view owners t s)
    (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (lookupT : t.blocks loc.1 = some [rt]) (lookupS : s.blocks loc.1 = some [rs])
    (sameTag : rt.info.tag = rs.info.tag) :
    ProtectorEnd.BlocksEqual s.calls (retagged s loc rs call).blocks (retagged t loc rt call).blocks := by
  obtain ⟨ancT, protT, _⟩ := root_info wfT lookupT
  obtain ⟨ancS, protS, _⟩ := root_info wfS lookupS
  have rootPath : rt.info.path = rs.info.path := by simp [Sparse.ItemInfo.path, ancT, ancS, sameTag]
  have rooted (off : Int) : rt.project off = rs.project off := by
    have equal : rt.effective off = rs.effective off := by
      rw [root_permission wfT lookupT, root_permission wfS lookupS, related.heapDomain]
    simp [Sparse.Item.project, rootPath, protT, protS, equal]
  intro b
  by_cases h : b = loc.1
  · subst b
    simp only [retagged, replaceBlock, ↓reduceIte, ProtectorEnd.BlockEqual]
    intro off
    simp only [List.map_cons, List.map_nil, rootPath, ← related.nextTag, rooted]
    let new := (reservedChild rs.info.path s.nextTag call loc.2).project off
    let prev := rs.project off
    change ProtectedWrite.TreeEqual s.calls .forwards [prev, new] [prev, new]
    have ne : new.tag ≠ prev.tag := by
      intro eq
      have length := congrArg List.length eq
      simp [new, prev, reservedChild, newChild, Sparse.Item.project, Sparse.ItemInfo.path] at length
    refine ⟨rfl, ?_⟩
    intro a ha c hc same
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hc
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    · exact ⟨rfl, .refl _⟩
    · exact (ne same.symm).elim
    · exact (ne same).elim
    · exact ⟨rfl, .refl _⟩
  · simpa [retagged, replaceBlock, h] using related.blocks b

private theorem own_singleton_unique {owners : CallMap} {fresh : Sparse.NumericTag} {call : CallId}
    {tag : Tag} {loc : Location} (unique : owners.uniqueOwner)
    (older : OwnersBelow owners fresh) (last : tag.getLast? = some fresh) :
    (ownCall owners call [(tag, loc)]).uniqueOwner := by
  have new_not_old : ∀ c payload l, owners c = some payload → (tag, l) ∈ payload → False := by
    intro c payload l owned atLoc
    obtain ⟨n, num, h⟩ := older c payload tag l owned atLoc
    rw [last] at num
    cases num
    omega
  intro c d p q path l r hp hq mp mq
  by_cases cNew : c = call <;> by_cases dNew : d = call
  · exact cNew.trans dNew.symm
  · have payload : [(tag, loc)] = p := by simpa [ownCall, cNew] using hp
    subst p
    have pathEq : path = tag := congrArg Prod.fst (List.mem_singleton.mp mp)
    subst path
    exact (new_not_old d q r (by simpa [ownCall, dNew] using hq) mq).elim
  · have payload : [(tag, loc)] = q := by simpa [ownCall, dNew] using hq
    subst q
    have pathEq : path = tag := congrArg Prod.fst (List.mem_singleton.mp mq)
    subst path
    exact (new_not_old c p l (by simpa [ownCall, cNew] using hp) mp).elim
  · exact unique _ _ _ _ _ _ _ (by simpa [ownCall, cNew] using hp)
      (by simpa [ownCall, dNew] using hq) mp mq

private theorem retagged_related {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State} {loc : Location} {call : CallId}
    {rt rs : Sparse.Item} (related : StateRel scalarRel view owners t s)
    (empty : owners call = some []) (older : OwnersBelow owners s.nextTag)
    (blocks : ProtectorEnd.BlocksEqual s.calls (retagged s loc rs call).blocks (retagged t loc rt call).blocks) :
    StateRel scalarRel view (ownCall owners call [(rs.info.path ++ [s.nextTag], loc)])
      (retagged t loc rt call) (retagged s loc rs call) := by
  have live := related.live call [] empty
  refine ⟨related.heapDomain, blocks, congrArg (· + 1) related.nextTag, related.nextCall,
    related.calls, ?_, ?_, own_singleton_unique related.uniqueOwner older (by simp)⟩
  · intro l present
    rcases related.heap l present with pub | localHeap | ⟨c, tag, payload, active, owned, mem⟩
    · exact Or.inl pub
    · exact Or.inr (Or.inl localHeap)
    · have notCall : c ≠ call := by
        intro eq
        subst c
        rw [empty] at owned
        cases owned
        cases mem
      exact Or.inr (Or.inr ⟨c, tag, payload, active, by simpa [ownCall, notCall] using owned, mem⟩)
  · intro c payload owned
    by_cases same : c = call
    · exact same.symm ▸ live
    · exact related.live c payload (by simpa [ownCall, same] using owned)

-- The runtime snapshot for a successful retag, with arbitrary old aliases.

theorem retag_reserved_runtime {s next : Sparse.State} {loc : Location} {call : CallId}
    {old : Sparse.NumericTag} {tree : Sparse.Tree} {parent : Sparse.Item}
    (lookup : s.blocks loc.1 = some tree)
    (found : tree.find? (fun item => item.info.tag == old) = some parent)
    (fresh : NoProtector s call) (run : retag s loc old call = some next) :
    ReservedRetag next call (parent.info.path ++ [s.nextTag]) loc := by
  obtain ⟨matched, front, suffix, splitTree, before⟩ := List.find?_eq_some_iff_append.mp found
  let child := newChild parent.info.path s.nextTag call
  let initialized := reservedChild parent.info.path s.nextTag call loc.2
  have matchedTag : parent.info.tag = old := beq_iff_eq.mp matched
  have split : tree.takeWhile (fun item => item.info.tag != parent.info.tag) = front ∧
      tree.dropWhile (fun item => item.info.tag != parent.info.tag) = parent :: suffix := by
    rw [splitTree, matchedTag]
    clear splitTree found lookup run fresh
    induction front with
    | nil => simp [matchedTag]
    | cons head tail ih =>
      have noMatch : head.info.tag ≠ old := by simpa using before head (by simp)
      have rest : ∀ a ∈ tail, !(a.info.tag == old) :=
        fun a ha => before a (List.mem_cons_of_mem _ ha)
      obtain ⟨take, drop⟩ := ih rest
      simp [noMatch, take, drop]
  let pre := front ++ parent :: suffix.takeWhile (beforeChildren parent)
  let post := suffix.dropWhile (beforeChildren parent)
  have oldTree : tree = pre ++ post := by
    simp [pre, post, List.append_assoc, splitTree, List.takeWhile_append_dropWhile]
  have insertion : insertChild parent child tree = pre ++ child :: post := by
    simp [insertChild, split.1, split.2, pre, post, List.append_assoc]
  let inserted := replaceBlock s.blocks loc.1 (pre ++ child :: post)
  have live : call ∈ s.calls := by
    by_cases h : call ∈ s.calls
    · exact h
    · simp [retag, h] at run
  have opened : retag s loc old call =
      if tree.any (fun item => item.info.tag == s.nextTag) then none else
        (inserted.read s.calls ⟨loc, s.nextTag, 1⟩).bind
          (fun blocks => some {s with blocks, nextTag := s.nextTag + 1}) := by
    have insertedEq : insertChild parent (newChild parent.info.path s.nextTag call) tree =
        pre ++ child :: post := insertion
    simp [retag, live, lookup, found, insertedEq, inserted]
  rw [opened] at run
  have absent : tree.any (fun item => item.info.tag == s.nextTag) = false := by
    split at run
    · cases run
    · exact Bool.eq_false_iff.mpr (by assumption)
  rw [absent] at run
  obtain ⟨out, readRun, equal⟩ := Option.bind_eq_some_iff.mp run
  have eq := Option.some.inj equal
  subst next
  have preFind : ((pre.map Sparse.Item.info).find? (fun info => info.tag == s.nextTag)) = none := by
    apply List.find?_eq_none.mpr
    intro info member
    obtain ⟨item, mem, rfl⟩ := List.mem_map.mp member
    exact List.any_eq_false.mp absent item (by simp [oldTree, mem])
  have tagPath : Sparse.tagPath ((pre ++ child :: post).map Sparse.Item.info)
      s.nextTag = child.info.path := by
    simp [Sparse.tagPath, List.find?_append, preFind, child, newChild]
  have present : ((pre ++ child :: post).map Sparse.Item.info).any
      (fun info => info.tag == s.nextTag) = true :=
    List.any_eq_true.mpr ⟨child.info, by simp, by simp [child, newChild]⟩
  let access := fun item : Sparse.Item => item.read s.calls child.info.path [loc.2]
  have childRead : access child = some initialized := by
    apply materialized
    simp [child, newChild, Sparse.Item.readAt, accessRelation, Sparse.Item.effective,
      applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal]
  have readEq : inserted.read s.calls ⟨loc, s.nextTag, 1⟩ =
      ((pre ++ child :: post).mapM access).map (replaceBlock s.blocks loc.1) := by
    change (inserted loc.1).bind (fun items =>
      if (items.map Sparse.Item.info).any (fun info => info.tag == s.nextTag) then
        (items.mapM fun (item : Sparse.Item) => item.read s.calls (Sparse.tagPath (items.map Sparse.Item.info) s.nextTag)
          (Sparse.Place.offsets ⟨loc, s.nextTag, 1⟩)).bind
          (fun next => some (fun b => if b = loc.1 then some next else inserted b))
      else none) = _
    have here : inserted loc.1 = some (pre ++ child :: post) := by simp [inserted, replaceBlock]
    have offsets : Sparse.Place.offsets ⟨loc, s.nextTag, 1⟩ = [loc.2] := by
      simp [Sparse.Place.offsets, List.range_succ]
    rw [here, Option.bind_some, ite_eq_left present, tagPath, offsets]
    change ((pre ++ child :: post).mapM access).bind _ = _
    cases (pre ++ child :: post).mapM access with
    | none => rfl
    | some tree =>
      apply congrArg some
      funext b
      by_cases h : b = loc.1 <;> simp [h, inserted, replaceBlock]
  obtain ⟨items, reads, outEq⟩ := Option.map_eq_some_iff.mp (readEq ▸ readRun)
  have outReads : ∃ left right, pre.mapM access = some left ∧ post.mapM access = some right ∧
      items = left ++ initialized :: right := by
    rw [List.mapM_append, List.mapM_cons, childRead] at reads
    cases leftEq : pre.mapM access with
    | none => simp [leftEq] at reads
    | some left =>
      cases rightEq : post.mapM access with
      | none => simp [leftEq, rightEq] at reads
      | some right =>
        simp [leftEq, rightEq] at reads
        exact ⟨left, right, rfl, rfl, reads.symm⟩
  obtain ⟨left, right, lRun, rRun, rfl⟩ := outReads
  have nextAt : out loc.1 = some (left ++ initialized :: right) := by
    simp [← outEq, replaceBlock]
  have keepsInfo (xs ys : Sparse.Tree) (run : xs.mapM access = some ys) :
      ys.map Sparse.Item.info = xs.map Sparse.Item.info := by
    induction xs generalizing ys with
    | nil => simpa using run.symm
    | cons head rest ih =>
      rw [List.mapM_cons] at run
      obtain ⟨result, headRun, run⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨others, restRun, same⟩ := Option.bind_eq_some_iff.mp run
      have equal := Option.some.inj same
      have info : result.info = head.info := by
        unfold access Sparse.Item.read at headRun
        split at headRun <;> cases headRun
        rfl
      rw [← equal]
      simp [info, ih _ restRun]
  refine ⟨⟨_, initialized, nextAt, by simp, rfl, rfl, ?_⟩, ?_⟩
  · simp [initialized, reservedChild, Sparse.Item.effective]
  · intro b items hb item mem off prot init
    change out b = some items at hb
    by_cases h : b = loc.1
    · subst b
      rw [nextAt] at hb
      cases hb
      have oldItem {xs ys : Sparse.Tree} (run : xs.mapM access = some ys)
          (part : ∀ i ∈ xs, i ∈ tree) (member : item ∈ ys) : False := by
        have oldInfo := List.mem_map_of_mem (f := Sparse.Item.info) member
        rw [keepsInfo _ _ run] at oldInfo
        obtain ⟨prev, hm, same⟩ := List.mem_map.mp oldInfo
        rw [← same] at prot
        exact fresh loc.1 tree lookup prev (part prev hm) prot
      rcases List.mem_append.mp mem with hl | hr
      · exact (oldItem lRun (fun i hm => by simp [oldTree, hm]) hl).elim
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨rfl, child_init init, rfl⟩
        · exact (oldItem rRun (fun i hm => by simp [oldTree, hm]) hr).elim
    · have before : s.blocks b = some items := by simpa [← outEq, replaceBlock, h] using hb
      exact (fresh b items before item mem prot).elim

-- Paired call opening and preservation of the old protector witnesses.

private theorem initial_fresh {s : Sparse.State} (wf : Source.StateWF s) : NoProtector s s.nextCall := by
  intro b tree lookup item mem prot
  have below := ((wf.metadata.treeValid _ _ (layout_at lookup)).2.2.2 item.info
    (List.mem_map_of_mem mem)).2.1
  cases h : item.info.protector with
  | none => simp [h] at prot
  | some p =>
    have eq : p.call = s.nextCall := by simpa [h] using prot
    exact (Nat.ne_of_lt (below p h)) eq

private theorem init_call_fresh {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} (related : StateRel scalarRel view owners t s) (wf : Source.StateWF s) :
    owners s.nextCall = none ∧
      FreshEntryCall (ownCall owners s.nextCall []) (initCall s) s.nextCall := by
  refine ⟨?_, ⟨by simp [ownCall], initial_fresh wf⟩⟩
  cases h : owners s.nextCall with
  | none => rfl
  | some p =>
    have live := related.calls.symm ▸ related.live s.nextCall p h
    exact (Nat.lt_irrefl _ (wf.metadata.callsFresh _ live)).elim


private theorem protector_after_init {calls : List CallId} {fresh : CallId}
    {p : Option Protector} (absent : p.map Protector.call ≠ some fresh) :
    protectorActive (fresh :: calls) p = protectorActive calls p := by
  cases p with
  | none => rfl
  | some prot =>
    have old : prot.call ≠ fresh := fun same => absent (congrArg some same)
    simp [protectorActive, old]

private theorem calls_after_init {s : Sparse.State} (wf : Source.StateWF s)
    {b : Block} {tree : Sparse.Tree} (lookup : s.blocks b = some tree)
    {item : Sparse.Item} (mem : item ∈ tree) :
    protectorActive (initCall s).calls item.info.protector =
      protectorActive s.calls item.info.protector :=
  protector_after_init (initial_fresh wf b tree lookup item mem)

theorem write_after_init {s : Sparse.State} {p : Sparse.Place} {tree : Sparse.Tree}
    (wf : Source.StateWF s) (lookup : s.blocks p.location.1 = some tree) :
    ProtectedWrite.write tree (initCall s).calls p = ProtectedWrite.write tree s.calls p := by
  have pointwise (via : Tag) (item : Sparse.Item) (member : item ∈ tree) :
      ProtectedWrite.writeItem (initCall s).calls via p.offsets item =
        ProtectedWrite.writeItem s.calls via p.offsets item := by
    unfold ProtectedWrite.writeItem
    have atOffset (off : Int) : ProtectedWrite.writeAt (initCall s).calls via item off =
        ProtectedWrite.writeAt s.calls via item off := by
      unfold ProtectedWrite.writeAt
      rw [calls_after_init wf lookup member]
    simp only [atOffset]
  have scan (via : Tag) (items : Sparse.Tree) (part : ∀ i ∈ items, i ∈ tree) :
      items.mapM (ProtectedWrite.writeItem (initCall s).calls via p.offsets) =
        items.mapM (ProtectedWrite.writeItem s.calls via p.offsets) := by
    induction items with
    | nil => rfl
    | cons item rest ih =>
      rw [List.mapM_cons, List.mapM_cons, pointwise via item (part item (by simp)),
        ih (fun i mem => part i (List.mem_cons_of_mem _ mem))]
  unfold ProtectedWrite.write
  split
  · rfl
  · cases tree.find? (fun item => item.info.tag == p.tag) with
    | none => rfl
    | some accessed => exact scan accessed.info.path tree (fun _ mem => mem)

private theorem init_wf {s : Sparse.State} (wf : Source.StateWF s) :
    Source.StateWF (initCall s) := by
  refine { wf with metadata := ?_, protectedParents := ?_, noActiveCousins := ?_ }
  · refine { wf.metadata with callsUnique := ?_, callsFresh := ?_, treeValid := ?_ }
    · apply List.nodup_cons.mpr
      exact ⟨fun live => Nat.lt_irrefl _ (wf.metadata.callsFresh _ live), wf.metadata.callsUnique⟩
    · intro call live
      have h : call ∈ s.nextCall :: s.calls := live
      rcases List.mem_cons.mp h with rfl | mem
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (wf.metadata.callsFresh _ mem)
    · intro b infos lookup
      obtain ⟨pos, unique, root, all⟩ := wf.metadata.treeValid b infos lookup
      refine ⟨pos, unique, root, ?_⟩
      intro i mem
      obtain ⟨tag, prot, ancestry⟩ := all i mem
      exact ⟨tag, fun p hp => Nat.lt_succ_of_lt (prot p hp), ancestry⟩
  · intro b tree lookup a ma c mc pc off init live
    rw [calls_after_init wf lookup mc] at live
    exact wf.protectedParents b tree lookup a ma c mc pc off init live
  · intro b tree lookup a ma c mc cousin off permission
    unfold Source.activeOrProtectedInit at permission
    rw [calls_after_init wf lookup ma] at permission
    exact wf.noActiveCousins b tree lookup a ma c mc cousin off permission

private theorem transport_conflicted {calls next : List CallId} {tree : Tree} {tag : Tag} {p : Bool}
    (same : ∀ node ∈ tree, protectorActive next node.protector = protectorActive calls node.protector)
    (h : ProtectedWrite.PseudoConflicted calls tree tag p) :
    ProtectedWrite.PseudoConflicted next tree tag p := by
  cases h with
  | conflicted => exact .conflicted
  | cousin n mem rel live perm init => exact .cousin n mem rel ((same n mem).trans live) perm init

private theorem transport_pseudoDisabled {calls next : List CallId} {tree : Tree} {tag : Tag}
    {p : Permission}
    (same : ∀ node ∈ tree, protectorActive next node.protector = protectorActive calls node.protector)
    (h : ProtectedWrite.PseudoDisabled calls tree tag p) :
    ProtectedWrite.PseudoDisabled next tree tag p := by
  cases h with
  | disabled => exact .disabled
  | cousin n p mem rel live perm neq => exact .cousin n p mem rel ((same n mem).trans live) perm neq

private theorem transport_disabled {calls next : List CallId} {tree : Tree} {tag witness : Tag}
    (same : ∀ node ∈ tree, protectorActive next node.protector = protectorActive calls node.protector)
    (h : ProtectedWrite.DisabledInPractice calls tree tag witness) :
    ProtectedWrite.DisabledInPractice next tree tag witness := by
  obtain ⟨n, mem, eq, includes, old⟩ := h
  refine ⟨n, mem, eq, includes, ?_⟩
  generalize n.perm = p at old ⊢
  cases old with
  | initialized => exact .initialized
  | lazy witness => exact .lazy (transport_pseudoDisabled same witness)

private theorem transport_permission {calls next : List CallId} {left right : Tree} {tag : Tag}
    {prot : Option Protector} {p q : LazyPermission}
    (sameL : ∀ node ∈ left, protectorActive next node.protector = protectorActive calls node.protector)
    (sameR : ∀ node ∈ right, protectorActive next node.protector = protectorActive calls node.protector)
    (sameProt : protectorActive next prot = protectorActive calls prot)
    (h : ProtectedWrite.PermEqUpTo calls left right tag prot .forwards p q) :
    ProtectedWrite.PermEqUpTo next left right tag prot .forwards p q := by
  cases h with
  | refl p => exact .refl p
  | pseudo init active p q =>
    exact .pseudo init (sameProt.trans active) (transport_conflicted sameL p) (transport_conflicted sameR q)
  | postProtector init p q inactive => exact .postProtector init p q (sameProt.trans inactive)
  | pseudoDisabled p q =>
    exact .pseudoDisabled (transport_pseudoDisabled sameL p) (transport_pseudoDisabled sameR q)
  | disabledParent witness p q init =>
    exact .disabledParent witness (transport_disabled sameL p) (transport_disabled sameR q) init
  | frozenParent witness init p q frozen => exact .frozenParent witness init p q frozen
  | directional init h => exact .directional init (sameProt.symm ▸ h)

private theorem init_blocks {t s : Sparse.State} (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (sameCalls : s.calls = t.calls) (sameCounter : s.nextCall = t.nextCall)
    (related : ProtectorEnd.BlocksEqual s.calls s.blocks t.blocks) :
    ProtectorEnd.BlocksEqual (initCall s).calls s.blocks t.blocks := by
  intro b
  have rel := related b
  cases hS : s.blocks b <;> cases hT : t.blocks b <;>
    simp only [hS, hT, ProtectorEnd.BlockEqual] at rel ⊢
  rename_i sourceTree targetTree
  intro off
  have old := rel off
  have sameL : ∀ n ∈ sourceTree.map (Sparse.Item.project off),
      protectorActive (initCall s).calls n.protector = protectorActive s.calls n.protector := by
    intro n member
    obtain ⟨item, mem, rfl⟩ := List.mem_map.mp member
    exact calls_after_init wfS hS mem
  have sameR : ∀ n ∈ targetTree.map (Sparse.Item.project off),
      protectorActive (initCall s).calls n.protector = protectorActive s.calls n.protector := by
    intro n member
    obtain ⟨item, mem, rfl⟩ := List.mem_map.mp member
    simpa [initCall, sameCalls, sameCounter, Sparse.Item.project] using calls_after_init wfT hT mem
  refine ⟨old.metadata, ?_⟩
  intro a ma c mc tag
  obtain ⟨prot, permissions⟩ := old.permissions a ma c mc tag
  exact ⟨prot, transport_permission sameL sameR (sameL a ma) permissions⟩

private theorem old_owner_of_empty {owners : CallMap} {call c : CallId}
    {payload : List (Tag × Location)} {tag : Tag} {loc : Location}
    (h : ownCall owners call [] c = some payload) (mem : (tag, loc) ∈ payload) :
    owners c = some payload := by
  by_cases new : c = call
  · simp [ownCall, new] at h
    cases h
    cases mem
  · simpa [ownCall, new] using h

theorem start_entry_call {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} (related : StateRel scalarRel view owners t s)
    (wfT : Source.StateWF t) (wfS : Source.StateWF s) (bound : OwnersBelow owners s.nextTag) :
    Source.PrimStep (Head programT) .initCall t (.val [.callId s.nextCall]) (initCall t) [] ∧
    Source.PrimStep (Head programS) .initCall s (.val [.callId s.nextCall]) (initCall s) [] ∧
    Source.StateWF (initCall t) ∧ Source.StateWF (initCall s) ∧
    StateRel scalarRel view (ownCall owners s.nextCall []) (initCall t) (initCall s) ∧
    FreshEntryCall (ownCall owners s.nextCall []) (initCall s) s.nextCall ∧
    OwnersBelow (ownCall owners s.nextCall []) (initCall s).nextTag := by
  obtain ⟨absent, fresh⟩ := init_call_fresh related wfS
  refine ⟨?_, ⟨[], _, _, rfl, rfl, .initCallIS s⟩, init_wf wfT, init_wf wfS, ?_, fresh, ?_⟩
  · rw [related.nextCall]
    exact ⟨[], _, _, rfl, rfl, .initCallIS t⟩
  · refine ⟨related.heapDomain, init_blocks (t := t) (s := s) wfT wfS related.calls related.nextCall related.blocks,
      related.nextTag, congrArg (· + 1) related.nextCall, ?_, ?_, ?_, ?_⟩
    · simp [initCall, related.calls, related.nextCall]
    · intro loc present
      rcases related.heap loc present with pub | localHeap | ⟨c, tag, payload, active, owned, mem⟩
      · exact Or.inl pub
      · exact Or.inr (Or.inl localHeap)
      · have ne : c ≠ s.nextCall := fun h => by
          subst c
          rw [absent] at owned
          cases owned
        exact Or.inr (Or.inr ⟨c, tag, payload, active, by simpa [ownCall, ne] using owned, mem⟩)
    · intro c payload hc
      by_cases fresh : c = s.nextCall
      · simp [initCall, fresh, related.nextCall]
      · exact List.mem_cons_of_mem _ (related.live c payload (by simpa [ownCall, fresh] using hc))
    · intro c d p q tag l r hp hq ml mr
      exact related.uniqueOwner _ _ _ _ _ _ _ (old_owner_of_empty hp ml) (old_owner_of_empty hq mr) ml mr
  · intro c payload tag loc owned mem
    exact bound c payload tag loc (old_owner_of_empty owned mem) mem


-- The local copy, writeback and entry frame at the call to f.

private theorem replace_existing {blocks : Sparse.Blocks} {b : Block} {tree : Sparse.Tree}
    (lookup : blocks b = some tree) : replaceBlock blocks b tree = blocks := by
  funext k
  by_cases same : k = b <;> simp [replaceBlock, same, lookup]

private theorem copy_cell {program : OpenCall.Program} {s : Sparse.State} {cell : Sparse.Place}
    {value : Sparse.Scalar} (wf : Source.StateWF s) (localCell : LocalCell s cell.location cell.tag)
    (size : cell.size = 1) (pointer : s.heap cell.location = some value) :
    Head program (.copy (.place cell)) s (.val [value]) s [] := by
  obtain ⟨item, lookup, tag, unprotected, _⟩ := localCell.root
  have entry := root_entry wf lookup (by simp [pointer])
  have sizeNonzero : cell.size ≠ 0 := by simp [size]
  have readAt := root_read item s.calls unprotected entry
    (via := item.info.path) (by simp [accessRelation, Relation.isLocal])
  have memory : Source.readMem s.heap cell.location.1 cell.location.2 cell.size = some [value] := by
    simp [size, Source.readMem, pointer]
  have borrow : s.blocks.read s.calls cell = some s.blocks := by
    simp [Sparse.Blocks.read, lookup, tag, Sparse.tagPath, Sparse.Place.offsets, size,
      List.range_succ, List.mapM_cons, readAt]
    exact replace_existing lookup
  exact .copyBind (.copyPositive sizeNonzero memory borrow)

private theorem write_cell {program : OpenCall.Program} {s : Sparse.State} {cell : Sparse.Place}
    {old value : Sparse.Scalar} (wf : Source.StateWF s) (localCell : LocalCell s cell.location cell.tag)
    (size : cell.size = 1) (pointer : s.heap cell.location = some old) :
    Head program (.write (.place cell) (.val [value])) s (.val [.poison])
      (OpenCall.overwrite s cell.location value) [] := by
  obtain ⟨item, lookup, tag, unprotected, _⟩ := localCell.root
  have entry := root_entry wf lookup (by simp [pointer])
  have access : ProtectedWrite.writeAt s.calls item.info.path item cell.location.2 =
      some ⟨.initialized, .active⟩ := by
    simp [ProtectedWrite.writeAt, unprotected, protectorActive, Sparse.Item.effective, entry,
      accessRelation, Relation.isLocal, applyAccessPerm, applyAccessPermInner, afterAccessInit]
  have writeItem : ProtectedWrite.writeItem s.calls item.info.path [cell.location.2] item =
      some item := by
    have entries : (fun off => if off = cell.location.2 then
        ProtectedWrite.writeAt s.calls item.info.path item off else item.entries off) = item.entries := by
      funext off
      by_cases h : off = cell.location.2 <;> simp [h, access, entry]
    simp [ProtectedWrite.writeItem, access, entries]
  have step : ProtectedWrite.write [item] s.calls cell = some [item] := by
    simp [ProtectedWrite.write, tag, size, Sparse.Place.offsets, List.range_succ, List.mapM_cons, writeItem]
  have head := OpenCall.Head.write (program := program) (value := value) size pointer lookup step
  rw [replace_existing lookup] at head
  exact .openCall head

private theorem do_setup {program : OpenCall.Program} {s tagged : Sparse.State}
    {cell : Sparse.Place} {loc : Location} {old : Sparse.NumericTag} {call : CallId}
    (wf : Source.StateWF s) (wf' : Source.StateWF tagged)
    (localCell : LocalCell s cell.location cell.tag) (localCell' : LocalCell tagged cell.location cell.tag)
    (size : cell.size = 1) (heap : tagged.heap = s.heap)
    (pointer : s.heap cell.location = some (.pointer loc old))
    (run : retag s loc old call = some tagged) (body : Source.Expr) :
    Source.Steps (Head program) 4 (retagThen cell call body) s body
      (OpenCall.overwrite tagged cell.location (.pointer loc s.nextTag)) := by
  let callExpr : Source.Expr := .val [.callId call]
  let place : Source.Expr := .place cell
  let initPtr : Source.Expr := .val [.pointer loc old]
  let newPtr : Source.Expr := .val [.pointer loc s.nextTag]
  let retagExpr : Source.Expr := .retag initPtr callExpr .mutable false 1 .fnEntry
  let finish := OpenCall.overwrite tagged cell.location (.pointer loc s.nextTag)
  refine ⟨OpenCall.seq (.write place retagExpr) body, s, ?_,
    OpenCall.seq (.write place newPtr) body, tagged, ?_,
    OpenCall.seq (.val [.poison]) body, finish, ?_, body, finish, ?_, rfl, rfl⟩
  · exact ⟨[.retagL (.val [.callId call]) .mutable false 1 .fnEntry, .writeR place, .letRhs none body],
      _, _, rfl, rfl, copy_cell wf localCell size pointer⟩
  · exact ⟨[.writeR place, .letRhs none body], _, _, rfl, rfl, .retagIS run⟩
  · exact ⟨[.letRhs none body], _, _, rfl, rfl,
      write_cell wf' localCell' size (by rw [heap]; exact pointer)⟩
  · exact ⟨[], _, _, rfl, rfl, .openCall (.pure (.letPS rfl))⟩

private theorem writeBack_domain {s : Sparse.State} {cell : Location} {old : Sparse.Scalar}
    (present : s.heap cell = some old) (new : Sparse.Scalar) (l : Location) :
    ((OpenCall.overwrite s cell new).heap l).isSome = (s.heap l).isSome := by
  by_cases same : l = cell <;> simp [OpenCall.overwrite, same, present]

private theorem writeBack_related {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {cell : Location} {old value : Sparse.Scalar}
    (related : StateRel scalarRel view owners t s) (localAt : view.localAt cell)
    (targetPointer : t.heap cell = some old) (sourcePointer : s.heap cell = some old) :
    StateRel scalarRel view owners (OpenCall.overwrite t cell value) (OpenCall.overwrite s cell value) := by
  refine { related with heapDomain := ?_, heap := ?_ }
  · intro l
    rw [writeBack_domain sourcePointer, writeBack_domain targetPointer, related.heapDomain]
  · intro l present
    by_cases h : l = cell
    · subst l
      exact Or.inr (Or.inl localAt)
    · have live : (t.heap l).isSome = true := (writeBack_domain targetPointer value l).symm ▸ present
      simpa [PublicAt, OpenCall.overwrite, h] using related.heap l live

private theorem writeBack_wf {s : Sparse.State} {cell : Location} {old value : Sparse.Scalar}
    (wf : Source.StateWF s) (present : s.heap cell = some old) :
    Source.StateWF (OpenCall.overwrite s cell value) := by
  have absence (loc : Location) :
      (OpenCall.overwrite s cell value).heap loc = none ↔ s.heap loc = none := by
    simp only [← Option.not_isSome_iff_eq_none, writeBack_domain present]
  refine { wf with metadata := ?_, roots := ?_ }
  · refine { wf.metadata with heapFinite := ?_, sameBlocks := ?_ }
    · obtain ⟨keys, covers⟩ := wf.metadata.heapFinite
      exact ⟨keys, fun loc found => covers loc (mt (absence loc).mpr found)⟩
    · intro b
      change (s.blocks.layout b).isSome = true ↔ _
      rw [wf.metadata.sameBlocks b]
      exact exists_congr (fun off => not_congr (absence (b, off)).symm)
  · intro b tree block root member path off
    have before := wf.roots b tree block root member path off
    generalize root.entries off = entry at before ⊢
    cases entry with
    | none => exact (absence (b, off)).mpr before
    | some p =>
      obtain ⟨init, permission⟩ := p
      cases init <;> cases permission <;> first
        | exact before
        | exact (absence (b, off)).mpr before
        | exact mt (absence (b, off)).mp before

private theorem retag_local_frame {s : Sparse.State} {loc : Location} {root : Sparse.Item} {call : CallId}
    {cell : Sparse.Place} (different : cell.location.1 ≠ loc.1)
    (localCell : LocalCell s cell.location cell.tag) :
    LocalCell (retagged s loc root call) cell.location cell.tag := by
  refine ⟨localCell.cell, ?_⟩
  simpa [retagged, replaceBlock, different] using localCell.root

private theorem overwrite_local_frame {s : Sparse.State} {cell : Sparse.Place} {value : Sparse.Scalar}
    (localCell : LocalCell s cell.location cell.tag) :
    LocalCell (OpenCall.overwrite s cell.location value) cell.location cell.tag := by
  refine ⟨?_, localCell.root⟩
  intro off
  by_cases eq : (cell.location.1, off) = cell.location
  · have offEq := congrArg Prod.snd eq
    change off = cell.location.2 at offEq
    simp [OpenCall.overwrite, offEq]
  · simpa [OpenCall.overwrite, eq] using localCell.cell off

private theorem activation_allocation {s : Sparse.State} {loc atCell : Location}
    {root : Sparse.Item} {old via : Sparse.NumericTag} {call : CallId} {value : Sparse.Scalar}
    (wf : Source.StateWF s) (lookup : s.blocks loc.1 = some [root])
    (tag : root.info.tag = old) (fresh : s.nextTag = via) :
    Activation.RetagAllocation (OpenCall.overwrite (retagged s loc root call) atCell value)
      loc old via call := by
  obtain ⟨anc, prot, defaultPerm⟩ := root_info wf lookup
  have info : root.info = Activation.rootInfo old := by
    cases h : root.info
    simp_all [Activation.rootInfo]
  have path : root.info.path = [old] := by simp [info, Activation.rootInfo, Sparse.ItemInfo.path]
  refine ⟨root.entries, (reservedChild root.info.path s.nextTag call loc.2).entries, ?_⟩
  have rootEq : root = ⟨Activation.rootInfo old, root.entries⟩ := by
    cases root
    simp_all
  have childEq : (reservedChild root.info.path s.nextTag call loc.2).info =
      Activation.retagInfo old via call := by
    simp [reservedChild, newChild, path, fresh, Activation.retagInfo, retagProtector]
  simp only [OpenCall.overwrite, retagged, replaceBlock, ↓reduceIte]
  have newEq : (reservedChild root.info.path s.nextTag call loc.2) =
      ⟨Activation.retagInfo old via call, (reservedChild root.info.path s.nextTag call loc.2).entries⟩ := by
    exact congrArg (fun info => Sparse.Item.mk info _) childEq
  simp only [Option.some.injEq, List.cons.injEq, and_true]
  exact ⟨rootEq, newEq⟩

private theorem setup_outside {s : Sparse.State} {loc cell : Location}
    {root : Sparse.Item} {call : CallId} {val : Sparse.Scalar} :
    Outside loc.1 cell.1 s (OpenCall.overwrite (retagged s loc root call) cell val) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro b outside _
    simp [OpenCall.overwrite, retagged, replaceBlock, outside]
  · intro l _ outside
    have different : l ≠ cell := fun eq => outside (congrArg Prod.fst eq)
    simp [OpenCall.overwrite, retagged, different]

theorem retag_setup_reserved {programT programS : OpenCall.Program} {scalarRel : OpenCall.ScalarRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State} {loc : Location}
    {old : Sparse.NumericTag} {cell : Sparse.Place} {call : CallId}
    (related : StateRel scalarRel view owners t s)
    (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootReferent t loc old) (rootS : RootReferent s loc old)
    (opened : FreshEntryCall owners s call) (bound : OwnersBelow owners s.nextTag)
    (pointer : PointerCell view t s cell loc old)
    (publicValue : PublicAt scalarRel t.heap s.heap loc)
    (argFT argFS argGT argGS : Source.Result) :
    ∃ tag t' s', tag = [old, s.nextTag] ∧
      Source.Steps (Head programT) 4 (retagThen cell call (beforeF cell call argFT argGT true))
        t (beforeF cell call argFT argGT true) t' ∧
      Source.Steps (Head programS) 4 (retagThen cell call (beforeF cell call argFS argGS false))
        s (beforeF cell call argFS argGS false) s' ∧
      OpenCall.FramedState scalarRel view (ownCall owners call [(tag, loc)])
        call tag cell.location loc (.reserved false) t' s' ∧
      Source.StateWF t' ∧ LocalCleanup t' s' loc cell.location cell.tag ∧
      OwnersBelow (ownCall owners call [(tag, loc)]) s'.nextTag ∧
      PublicAt scalarRel t'.heap s'.heap loc ∧
      Activation.Site cell loc old s.nextTag call t' s' ∧
      Outside loc.1 cell.location.1 t t' ∧ Outside loc.1 cell.location.1 s s' := by
  obtain ⟨rt, lookupT, oldT⟩ := rootT.root
  obtain ⟨rs, lookupS, oldS⟩ := rootS.root
  have liveT := related.live call [] opened.empty
  have liveS := related.calls.symm ▸ liveT
  let tag := rs.info.path ++ [s.nextTag]
  let taggedT := retagged t loc rt call
  let taggedS := retagged s loc rs call
  let t' := OpenCall.overwrite taggedT cell.location (.pointer loc s.nextTag)
  let s' := OpenCall.overwrite taggedS cell.location (.pointer loc s.nextTag)
  have same : rs.info.path = [old] := by
    simp [Sparse.ItemInfo.path, (root_info wfS lookupS).1, oldS]
  have tagEq : tag = [old, s.nextTag] := by simp [tag, same]
  have tagLast : tag.getLastD 0 = s.nextTag := by simp [tag]
  have runT := retag_root wfT liveT rootT.allocated lookupT oldT
  have runS := retag_root wfS liveS rootS.allocated lookupS oldS
  have taggedWF_T := retagged_wf wfT lookupT rootT.allocated liveT
  have taggedWF_S := retagged_wf wfS lookupS rootS.allocated liveS
  have tCell := retag_local_frame (root := rt) (call := call) pointer.cleanup.separate pointer.cleanup.targetCell
  have sCell := retag_local_frame (root := rs) (call := call) pointer.cleanup.separate pointer.cleanup.sourceCell
  have newRel := retagged_related related opened.empty bound
    (paired_roots related wfT wfS lookupT lookupS (oldT.trans oldS.symm))
  have targetRun : Source.Steps (Head programT) 4
      (retagThen cell call (beforeF cell call argFT argGT true)) t
      (beforeF cell call argFT argGT true) t' := by
    simpa [t', ← related.nextTag] using do_setup (program := programT) wfT taggedWF_T
      pointer.cleanup.targetCell tCell pointer.size rfl pointer.targetPointer runT
      (beforeF cell call argFT argGT true)
  have sourceRun : Source.Steps (Head programS) 4
      (retagThen cell call (beforeF cell call argFS argGS false)) s
      (beforeF cell call argFS argGS false) s' :=
    do_setup wfS taggedWF_S pointer.cleanup.sourceCell sCell pointer.size rfl
      pointer.sourcePointer runS (beforeF cell call argFS argGS false)
  have foundS : [rs].find? (fun item => item.info.tag == old) = some rs := by simp [oldS]
  have runtime := retag_reserved_runtime lookupS foundS opened.fresh runS
  have newFrame : OpenCall.Frame view (ownCall owners call [(tag, loc)]) call tag cell.location loc
      (.reserved false) t' s' := by
    refine ⟨by simp [ownCall], pointer.localAt, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tagLast]
      simp [t', OpenCall.overwrite]
    · rw [tagLast]
      simp [s', OpenCall.overwrite]
    · intro impossible
      cases impossible
    · exact runtime.protectedEntry
    · exact runtime.footprint
  have distinct : loc ≠ cell.location := by
    intro same
    exact pointer.cleanup.separate (congrArg Prod.fst same.symm)
  have cleanup : LocalCleanup t' s' loc cell.location cell.tag :=
    ⟨pointer.cleanup.separate, overwrite_local_frame tCell, overwrite_local_frame sCell⟩
  refine ⟨tag, t', s', tagEq, targetRun, sourceRun, ?_, writeBack_wf taggedWF_T pointer.targetPointer,
    cleanup, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨writeBack_related newRel pointer.localAt pointer.targetPointer pointer.sourcePointer,
      writeBack_wf taggedWF_S pointer.sourcePointer, newFrame⟩
  · intro c payload path l owned mem
    by_cases here : c = call
    · have p : [(tag, loc)] = payload := by simpa [ownCall, here] using owned
      subst payload
      have eq : path = tag := congrArg Prod.fst (List.mem_singleton.mp mem)
      subst path
      exact ⟨s.nextTag, by simp [tag], Nat.lt_succ_self _⟩
    · obtain ⟨n, number, below⟩ := bound c payload path l
        (by simpa [ownCall, here] using owned) mem
      exact ⟨n, number, Nat.lt_succ_of_lt below⟩
  · simpa [PublicAt, t', s', taggedT, taggedS, OpenCall.overwrite, retagged, distinct] using publicValue

  · refine ⟨pointer.size, cleanup, ?_, ?_, ?_⟩
    · simpa [s', taggedS, OpenCall.overwrite, retagged, distinct] using rootS.allocated
    · exact activation_allocation wfT lookupT oldT related.nextTag.symm
    · exact activation_allocation wfS lookupS oldS rfl
  · exact setup_outside
  · exact setup_outside

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
