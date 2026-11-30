module
public import Silmaril.Formats.Sqlite.Integrity.Tree.Defs
public import Mathlib.Data.List.Chain

/-! # SQLite's rowid bookkeeping decides `BTree.Ordered`

`sqliteOrder maxKey tree` passes exactly when the in-order entries followed by
the bound `maxKey` (as a separator) form a chain of `Entry.Step`, and reports
the first key of that sequence as `*piMinKey`. The induction needs only the
shape fact that an interior node has one more child than separators
(`Shaped`), which `BTree.At` provides. -/
@[expose] public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Tree

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Tree

/-- Each interior node has one more child than separator rowids. -/
inductive Shaped : BTree → Prop
  | leaf {number : Nat} {contents : Leaf} : Shaped (.leaf number contents)
  | node {number : Nat} {interior : Interior.Node} {children : List BTree} :
      children.length = interior.rowids.length + 1 → (∀ child ∈ children, Shaped child) →
      Shaped (.node number interior children)

/-- The first key of `entries`, or `bound` when there is none. -/
def firstKey (entries : List Entry) (bound : Int) : Int := (entries.head?.map Entry.key).getD bound

theorem step_row {a : Entry} {b : Int} : Entry.Step a (.row b) ↔ a.key < b := by
  cases a <;> rfl

theorem step_separator_left {a : Int} {b : Entry} : Entry.Step (.separator a) b ↔ a < b.key := by
  cases b <;> rfl

theorem step_le {a b : Entry} (h : Entry.Step a b) : a.key ≤ b.key := by
  cases a <;> cases b <;> simp_all [Entry.Step, Entry.key] <;> omega

theorem checkKeys_reverse (l : List Int) : ∀ (canEqual : Bool) (maxKey : Int),
    ((checkKeys canEqual maxKey l.reverse).1 = true ↔
      l.IsChain (· < ·) ∧
        ∀ last ∈ l.getLast?, if canEqual then last ≤ maxKey else last < maxKey) ∧
    (checkKeys canEqual maxKey l.reverse).2 = l.head?.getD maxKey := by
  induction l using List.reverseRecOn with
  | nil => intro canEqual maxKey; simp [checkKeys]
  | append_singleton l x ih =>
    intro canEqual maxKey
    obtain ⟨ih1, ih2⟩ := ih false x
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, checkKeys, Bool.and_eq_true, decide_eq_true_eq, ih1, ih2,
      List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
      Option.some.injEq, forall_eq', Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, by cases l <;> simp⟩
    rw [List.isChain_append]
    simp only [List.isChain_singleton, List.head?_cons, Option.mem_def, Option.some.injEq,
      forall_eq', true_and]
    constructor
    · rintro ⟨hx, hl, hlast⟩; exact ⟨⟨hl, hlast⟩, hx⟩
    · rintro ⟨⟨hl, hlast⟩, hx⟩; exact ⟨hx, hl, hlast⟩

theorem leaf_spec (contents : Leaf) (number : Nat) (maxKey : Int) :
    ((sqliteOrder maxKey (.leaf number contents)).1 = true ↔
      ((BTree.leaf number contents).entries ++ [Entry.separator maxKey]).IsChain Entry.Step) ∧
    (sqliteOrder maxKey (.leaf number contents)).2 =
      firstKey (BTree.leaf number contents).entries maxKey := by
  obtain ⟨h1, h2⟩ := checkKeys_reverse contents.rowids true maxKey
  simp only [sqliteOrder, BTree.entries, firstKey, h1, h2]
  refine ⟨?_, by cases contents.rowids <;> simp [Entry.key]⟩
  rw [List.isChain_append, List.isChain_map]
  simp only [List.isChain_singleton, true_and, ↓reduceIte, List.head?_cons, Option.mem_def,
    Option.some.injEq, forall_eq', List.getLast?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨hl, hlast⟩
    refine ⟨?_, ?_⟩
    · exact hl.imp fun a b h => (step_row (a := .row a)).mpr h
    · rintro x ⟨a, ha, rfl⟩; exact hlast a ha
  · rintro ⟨hl, hlast⟩
    exact ⟨hl.imp fun a b h => (step_row (a := .row a)).mp h,
      fun a ha => hlast _ ⟨a, ha, rfl⟩⟩

/-- The induction hypothesis of the main lemma, for one tree. -/
def Spec (tree : BTree) : Prop :=
  ∀ maxKey, ((sqliteOrder maxKey tree).1 = true ↔
      (tree.entries ++ [Entry.separator maxKey]).IsChain Entry.Step) ∧
    (sqliteOrder maxKey tree).2 = firstKey tree.entries maxKey

theorem children_spec (maxKey : Int) :
    ∀ (keys : List Int) (children : List BTree), children.length = keys.length + 1 →
      (∀ child ∈ children, Spec child) →
      ((sqliteChildren maxKey keys children).1 = true ↔
        (interleave keys (children.map BTree.entries) ++ [Entry.separator maxKey]).IsChain
          Entry.Step) ∧
      (sqliteChildren maxKey keys children).2 =
        firstKey (interleave keys (children.map BTree.entries)) maxKey
  | [], [right], _, hspec => by
    simpa [sqliteChildren, interleave] using hspec right (by simp) maxKey
  | [], [], h, _ => by simp at h
  | [], _ :: _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | key :: keys, left :: rest, hlen, hspec => by
    obtain ⟨ihOk, ihMin⟩ := children_spec maxKey keys rest (by simpa using hlen)
      (fun child h => hspec child (List.mem_cons_of_mem _ h))
    obtain ⟨leftOk, leftMin⟩ := hspec left (by simp) key
    simp only [sqliteChildren, List.map_cons, interleave, Bool.and_eq_true, decide_eq_true_eq,
      ihOk, ihMin, leftOk, leftMin]
    refine ⟨?_, by cases left.entries <;> simp [firstKey, Entry.key]⟩
    rw [List.append_assoc, List.cons_append,
      List.isChain_split
        (l₂ := interleave keys (rest.map BTree.entries) ++ [Entry.separator maxKey]),
      List.isChain_cons (x := Entry.separator key)]
    have head :
        ∀ y ∈ (interleave keys (rest.map BTree.entries) ++ [Entry.separator maxKey]).head?,
        (Entry.Step (.separator key) y ↔
          key < firstKey (interleave keys (rest.map BTree.entries)) maxKey) := by
      intro y hy
      cases hi : interleave keys (rest.map BTree.entries) with
      | nil =>
        simp only [hi, List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy; simp [firstKey, step_separator_left, Entry.key]
      | cons e es =>
        simp only [hi, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy; simp [firstKey, step_separator_left]
    constructor
    · rintro ⟨⟨hr, hk⟩, hl⟩
      refine ⟨hl, fun y hy => (head y hy).mpr hk, hr⟩
    · rintro ⟨hl, hk, hr⟩
      obtain ⟨y, hy⟩ : ∃ y, y ∈ (interleave keys (rest.map BTree.entries) ++
          [Entry.separator maxKey]).head? := by
        cases interleave keys (rest.map BTree.entries) <;> simp
      exact ⟨⟨hr, (head y hy).mp (hk y hy)⟩, hl⟩

theorem spec_of_shaped {tree : BTree} (h : Shaped tree) : Spec tree := by
  induction h with
  | leaf => intro maxKey; exact leaf_spec _ _ maxKey
  | @node number interior children hlen _ ih =>
    intro maxKey
    simpa [sqliteOrder, BTree.entries] using
      children_spec maxKey (interior.rowids.map Int64.toInt) children (by simpa using hlen) ih

/-- Exactness of the transcription, for shaped trees. -/
theorem sqliteOrderOk_iff {tree : BTree} (h : Shaped tree) :
    sqliteOrderOk tree = true ↔ tree.Ordered :=
  (spec_of_shaped h largestInt64).1

/-! ## Rows -/

/-- The rowid of a row entry. -/
def rowKey : Entry → Option Int
  | .row key => some key
  | .separator _ => none

@[simp] theorem rowKey_row (key : Int) : rowKey (.row key) = some key := rfl
@[simp] theorem rowKey_separator (key : Int) : rowKey (.separator key) = none := rfl
@[simp] theorem rowKey_comp_row : rowKey ∘ Entry.row = some := rfl

theorem interleave_rows (keys : List Int) (parts : List (List Entry)) :
    (interleave keys parts).filterMap rowKey = (parts.map (·.filterMap rowKey)).flatten := by
  induction keys generalizing parts with
  | nil => simp [interleave, List.filterMap_flatten]
  | cons key keys ih =>
    cases parts with
    | nil => simp [interleave]
    | cons part parts =>
      simp only [interleave, List.filterMap_append, List.filterMap_cons, rowKey_separator, ih,
        List.map_cons, List.flatten_cons]

theorem entries_rows {tree : BTree} (h : Shaped tree) :
    tree.entries.filterMap rowKey = (tree.rows.filterMap Cell.rowid).map Int64.toInt := by
  induction h with
  | leaf =>
    simp only [BTree.entries, BTree.rows, Leaf.rowids, List.map_map, List.filterMap_map]
    rw [← Function.comp_assoc, rowKey_comp_row]
    simp
  | @node number interior children _ _ ih =>
    simp only [BTree.entries, BTree.rows, interleave_rows, List.map_map, List.filterMap_flatten,
      List.map_flatten]
    congr 1
    exact List.map_congr_left fun child h => by simpa using ih child h

theorem chain_head_lt : ∀ (x : Entry) (l : List Entry), (x :: l).IsChain Entry.Step →
    ∀ key ∈ l.filterMap rowKey, x.key < key
  | _, [], _ => by simp
  | x, y :: l, h => by
    rw [List.isChain_cons_cons] at h
    intro key hkey
    cases y with
    | row k =>
      simp only [List.filterMap_cons, rowKey, List.mem_cons] at hkey
      rcases hkey with rfl | hkey
      · exact step_row.mp h.1
      · exact lt_trans (step_row.mp h.1) (chain_head_lt _ _ h.2 key hkey)
    | separator k =>
      simp only [List.filterMap_cons, rowKey] at hkey
      exact lt_of_le_of_lt (step_le h.1) (chain_head_lt _ _ h.2 key hkey)

theorem chain_rows : ∀ (l : List Entry), l.IsChain Entry.Step →
    (l.filterMap rowKey).Pairwise (· < ·)
  | [], _ => by simp
  | x :: l, h => by
    have tail := chain_rows l (List.IsChain.tail h)
    cases x with
    | row k =>
      simp only [List.filterMap_cons, rowKey, List.pairwise_cons]
      exact ⟨chain_head_lt _ _ h, tail⟩
    | separator k => simpa [List.filterMap_cons] using tail

/-- Ordered trees have strictly increasing rowids across all their leaves. -/
theorem rows_lt {tree : BTree} (shaped : Shaped tree) (h : tree.Ordered) :
    ((tree.rows.filterMap Cell.rowid).map Int64.toInt).Pairwise (· < ·) := by
  have := chain_rows _ h
  rw [List.filterMap_append, entries_rows shaped] at this
  simpa [List.filterMap_cons] using this

end Silmaril.Proofs.Formats.Sqlite.Integrity.Tree
