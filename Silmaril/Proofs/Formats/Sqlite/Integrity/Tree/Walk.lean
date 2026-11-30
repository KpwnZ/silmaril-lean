module
public import Silmaril.Proofs.Formats.Sqlite.Integrity.Tree.Read
public import Silmaril.Proofs.Formats.Sqlite.Integrity.Tree.Order
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Subperm

/-! # The walker is exact for `TableTree` -/
public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Tree

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Tree

/-! ## Shape from the page contracts -/

/-- A table interior node has one rowid per cell. -/
theorem rowids_length {page : File.View} {usableSize number : Nat} {node : Interior.Node}
    (hat : Interior.NodeAt page usableSize number node) (kind : node.kind = .table) :
    node.rowids.length = node.cells.length := by
  have keys : ∀ cell ∈ node.cells, ∃ value, cell.key = .rowid value := by
    intro cell hcell
    have key := (hat.cells cell hcell).key
    rw [kind] at key
    obtain ⟨raw, -, h⟩ := key
    exact ⟨_, h⟩
  unfold Interior.Node.rowids
  generalize node.cells = cells at keys ⊢
  induction cells with
  | nil => rfl
  | cons cell cells ih =>
    obtain ⟨value, hvalue⟩ := keys cell (by simp)
    simp [hvalue, ih fun c h => keys c (List.mem_cons_of_mem _ h)]

theorem children_length (node : Interior.Node) :
    node.children.length = node.cells.length + 1 := by
  simp [Interior.Node.children]

theorem shaped_of_at {file : Bytes} {header : Header} {tree : BTree}
    (h : tree.At file header) : Shaped tree := by
  induction h with
  | leaf => exact .leaf
  | @node number interior children hpage hmap _ ih =>
    obtain ⟨kind, view, -, hat⟩ := hpage
    refine .node ?_ ih
    rw [rowids_length hat kind, ← children_length, ← hmap, List.length_map]

/-! ## Budget arithmetic -/

theorem pages_length (tree : BTree) : tree.pages.length = tree.nodes.length := by
  simp [BTree.pages]

theorem nodes_length_node (number : Nat) (interior : Interior.Node) (children : List BTree) :
    (BTree.node number interior children).nodes.length =
      (children.map fun child => child.nodes.length).sum + 1 := by
  simp [BTree.nodes, List.length_flatten, List.map_map, Function.comp_def]

theorem length_le_of_nodup {pages : List Nat} {count : Nat} (nodup : pages.Nodup)
    (range : ∀ number ∈ pages, 1 ≤ number ∧ number ≤ count) : pages.length ≤ count := by
  have sub : pages.Subperm (List.range' 1 count) := List.Nodup.subperm nodup fun x hx => by
    rw [List.mem_range'_1]; have := range x hx; omega
  have := sub.length_le
  simpa using this

/-! ## `leftHeight?` -/

theorem leftHeight?_lt {file : Bytes} {header : Header} :
    ∀ {fuel number height : Nat}, leftHeight? file header fuel number = some height →
      height < fuel
  | 0, _, _, h => by simp [leftHeight?] at h
  | fuel + 1, number, height, h => by
    unfold leftHeight? at h
    split at h
    · cases h; omega
    · split at h
      · obtain ⟨below, hbelow, rfl⟩ := Option.map_eq_some_iff.mp h
        have := leftHeight?_lt hbelow
        omega
      · cases h
    · cases h

theorem leftHeight?_complete {file : Bytes} {header : Header} {tree : BTree}
    (hat : tree.At file header) :
    ∀ {height fuel : Nat}, tree.Uniform height → height < fuel →
      leftHeight? file header fuel tree.number = some height := by
  induction hat with
  | leaf hpage =>
    intro height fuel hu hlt
    cases hu
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [leftHeight?, BTree.number, readPage?_complete hpage]
  | @node number interior children hpage hmap _ ih =>
    intro height fuel hu hlt
    cases hu with
    | @node height _ _ _ hchildren =>
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases children with
    | nil => simp [Interior.Node.children] at hmap
    | cons first rest =>
      have hhead : interior.children.head? = some first.number := by simp [← hmap]
      have := ih first (by simp) (hchildren first (by simp)) (show height < fuel by omega)
      show leftHeight? file header (fuel + 1) number = some (height + 1)
      simp [leftHeight?, readPage?_complete hpage, hhead, this]

/-! ## `build` -/

theorem buildAll_sound {f : Nat → Nat → Option (BTree × Nat)} {Q : BTree → Prop}
    (hf : ∀ budget number tree rest, f budget number = some (tree, rest) →
      tree.number = number ∧ Q tree) :
    ∀ (numbers : List Nat) (budget : Nat) (trees : List BTree) (rest : Nat),
      buildAll f budget numbers = some (trees, rest) →
      trees.map BTree.number = numbers ∧ ∀ tree ∈ trees, Q tree
  | [], _, trees, _, h => by
    simp [buildAll] at h; obtain ⟨rfl, -⟩ := h; simp
  | number :: numbers, budget, trees, rest, h => by
    unfold buildAll at h
    split at h
    · cases h
    · rename_i tree mid hhead
      split at h
      · cases h
      · rename_i others last htail
        cases h
        obtain ⟨hn, hq⟩ := hf _ _ _ _ hhead
        obtain ⟨hns, hqs⟩ := buildAll_sound hf numbers _ _ _ htail
        refine ⟨by simp [hn, hns], ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hq
        · exact hqs t ht

theorem build_sound {file : Bytes} {header : Header} :
    ∀ (height budget number : Nat) (tree : BTree) (rest : Nat),
      build file header height budget number = some (tree, rest) →
      tree.number = number ∧ tree.At file header ∧ tree.Uniform height
  | _, 0, _, _, _, h => by simp [build] at h
  | height, budget + 1, number, tree, rest, h => by
    unfold build at h
    split at h
    · rename_i contents hread
      cases h
      exact ⟨rfl, .leaf (readPage?_sound hread), .leaf⟩
    · rename_i below interior hread
      split at h
      · rename_i children mid hall
        cases h
        obtain ⟨hmap, hchildren⟩ := buildAll_sound
          (fun budget number tree rest h => by
            have := build_sound below budget number tree rest h
            exact ⟨this.1, this.2⟩) _ _ _ _ hall
        exact ⟨rfl, .node (readPage?_sound hread) hmap fun c hc => (hchildren c hc).1,
          .node fun c hc => (hchildren c hc).2⟩
      · cases h
    · cases h

theorem buildAll_complete {f : Nat → Nat → Option (BTree × Nat)} :
    ∀ (trees : List BTree) (budget : Nat),
      (∀ tree ∈ trees, ∀ budget, tree.nodes.length ≤ budget →
        f budget tree.number = some (tree, budget - tree.nodes.length)) →
      (trees.map fun tree => tree.nodes.length).sum ≤ budget →
      buildAll f budget (trees.map BTree.number) =
        some (trees, budget - (trees.map fun tree => tree.nodes.length).sum)
  | [], budget, _, _ => by simp [buildAll]
  | tree :: trees, budget, hf, hsum => by
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    have h1 := hf tree (by simp) budget (by omega)
    have h2 := buildAll_complete trees (budget - tree.nodes.length)
      (fun t ht => hf t (List.mem_cons_of_mem _ ht)) (by omega)
    simp only [buildAll, h1, h2, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem build_complete {file : Bytes} {header : Header} {tree : BTree}
    (hat : tree.At file header) :
    ∀ {height budget : Nat}, tree.Uniform height → tree.nodes.length ≤ budget →
      build file header height budget tree.number = some (tree, budget - tree.nodes.length) := by
  induction hat with
  | @leaf number contents hpage =>
    intro height budget hu hb
    cases hu
    obtain ⟨budget, rfl⟩ : ∃ b, budget = b + 1 :=
      ⟨budget - 1, by simp [BTree.nodes] at hb; omega⟩
    simp [build, BTree.number, BTree.nodes, readPage?_complete hpage]
  | @node number interior children hpage hmap _ ih =>
    intro height budget hu hb
    cases hu with
    | @node height _ _ _ hchildren =>
    rw [nodes_length_node] at hb ⊢
    obtain ⟨budget, rfl⟩ : ∃ b, budget = b + 1 := ⟨budget - 1, by omega⟩
    have hall := buildAll_complete (f := build file header height) children budget
      (fun c hc b hb => ih c hc (hchildren c hc) hb) (by omega)
    rw [hmap] at hall
    show build file header (height + 1) (budget + 1) number = _
    unfold build
    simp only [readPage?_complete hpage, hall]
    congr 2
    omega

/-! ## `walk?` -/

theorem walk?_sound {file : Bytes} {header : Header} {root : Nat} {tree : BTree}
    (h : walk? file header root = some tree) : TableTree file header root tree := by
  unfold walk? at h
  split at h
  · rename_i hscope
    split at h
    · cases h
    · rename_i height hheight
      split at h
      · cases h
      · rename_i built rest hbuild
        split at h
        · rename_i hcheck
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck hscope
          obtain ⟨⟨nodup, range, pages⟩, order⟩ := hcheck
          obtain ⟨hroot, hat, hu⟩ := build_sound _ _ _ _ _ hbuild
          exact {
            scope := hscope
            root := hroot
            realized := hat
            uniform := ⟨height, hu, leftHeight?_lt hheight⟩
            nodup, range, pages
            ordered := (sqliteOrderOk_iff (shaped_of_at hat)).mp order }
        · cases h
  · cases h

theorem walk?_complete {file : Bytes} {header : Header} {root : Nat} {tree : BTree}
    (h : TableTree file header root tree) : walk? file header root = some tree := by
  obtain ⟨scope, rfl, hat, ⟨height, hu, hdepth⟩, nodup, range, pages, ordered⟩ := h
  have hheight := leftHeight?_complete hat hu (show height < maxLevels by omega)
  have hlen := length_le_of_nodup nodup range
  rw [pages_length] at hlen
  have hbuild := build_complete hat hu hlen
  have horder := (sqliteOrderOk_iff (shaped_of_at hat)).mpr ordered
  have hcheck : (decide (tree.pages.Nodup ∧
      (∀ number ∈ tree.pages, 1 ≤ number ∧ number ≤ header.pageCount) ∧
      (∀ entry ∈ tree.nodes, entry.2.Valid header entry.1)) && sqliteOrderOk tree) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨nodup, range, pages⟩, horder⟩
  unfold walk?
  simp only [decide_eq_true scope, ↓reduceIte, hheight, hbuild, hcheck]

theorem walk?_eq_some_iff (file : Bytes) (header : Header) (root : Nat) (tree : BTree) :
    walk? file header root = some tree ↔ TableTree file header root tree :=
  ⟨walk?_sound, walk?_complete⟩

end Silmaril.Proofs.Formats.Sqlite.Integrity.Tree
