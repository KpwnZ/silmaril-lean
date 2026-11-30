module
public import Silmaril.Formats.Sqlite.Integrity.Interior.Defs

/-! # The interior reader agrees with the interior layout contract -/
public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Interior

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Interior

theorem mapM_eq_some_iff {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (ys : List β),
      l.mapM f = some ys ↔
        ys.length = l.length ∧ ∀ i (h : i < ys.length) (h' : i < l.length), f l[i] = some ys[i]
  | [], ys => by
    cases ys with
    | nil => simp [pure]
    | cons => simp [pure]
  | a :: l, ys => by
    have ih := mapM_eq_some_iff f l
    cases ys with
    | nil => simp [List.mapM_cons, Option.bind_eq_some_iff, pure]
    | cons y ys =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨b, hb, bs, hbs, rfl, rfl⟩
        obtain ⟨hl, h⟩ := (ih _).mp hbs
        refine ⟨hl, fun i hi hi' => ?_⟩
        cases i with
        | zero => exact hb
        | succ i => exact h i (by simpa using hi) (by simpa using hi')
      · rintro ⟨hl, h⟩
        refine ⟨y, h 0 (by simp) (by simp), ys, (ih _).mpr ⟨hl, fun i hi hi' => ?_⟩, rfl, rfl⟩
        exact h (i + 1) (by simpa using hi) (by simpa using hi')

theorem mapM_range_eq_some_iff {β : Type} (f : Nat → Option β) (n : Nat) (ys : List β) :
    (List.range n).mapM f = some ys ↔
      ys.length = n ∧ ∀ i (h : i < ys.length), f i = some ys[i] := by
  rw [mapM_eq_some_iff]
  simp only [List.length_range, List.getElem_range]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun i hi => h i hi (hl ▸ hi)⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun i hi _ => h i hi⟩

theorem readKey?_eq_some_iff (usable : File.View) (usableSize : Nat) (kind : LeafKind)
    (start keyEnd : Nat) (key : Interior.Key) :
    readKey? usable usableSize kind start = some (keyEnd, key) ↔
      KeyAt usable usableSize kind start keyEnd key := by
  cases kind with
  | table =>
    simp only [readKey?, KeyAt, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨raw, e, h, rfl, rfl⟩
      exact ⟨raw, h, rfl⟩
    · rintro ⟨raw, h, rfl⟩
      exact ⟨raw, keyEnd, h, rfl, rfl⟩
  | index =>
    simp only [readKey?, KeyAt]
    cases hv : Varint.readNat? usable start with
    | none => simp
    | some r =>
      obtain ⟨length, e⟩ := r
      simp only [Option.bind_eq_bind, Option.bind_some]
      by_cases hw : e ≤ start + 8 ∧ length < 2 ^ 32
      · rw [ite_eq_right (not_not_intro hw)]
        constructor
        · intro h
          refine ⟨length, ?_⟩
          split at h
          · next hl =>
            obtain ⟨payload, hp, he⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
            obtain ⟨hlen, hbytes⟩ := (mapM_range_eq_some_iff _ _ _).mp hp
            exact ⟨rfl, hw.1, hw.2, .inl ⟨hl, payload, rfl, hlen, fun i hi => hbytes i hi⟩⟩
          · next hl =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            exact ⟨rfl, hw.1, hw.2, .inr ⟨by omega, rfl⟩⟩
        · rintro ⟨length', he, -, -, hk⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
          rcases hk with ⟨hl, payload, rfl, hlen, hbytes⟩ | ⟨hl, rfl⟩
          · rw [ite_eq_left hl]
            exact Option.bind_eq_some_iff.mpr
              ⟨payload, (mapM_range_eq_some_iff _ _ _).mpr ⟨hlen, hbytes⟩, rfl⟩
          · rw [ite_eq_right (by omega)]
            rfl
      · rw [ite_eq_left hw]
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro length' he h8 h32
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        exact absurd ⟨h8, h32⟩ hw

theorem readCell?_eq_some_iff (usable : File.View) (usableSize : Nat) (kind : LeafKind)
    (offset : Nat) (cell : Interior.Cell) :
    readCell? usable usableSize kind offset = some cell ↔
      cell.offset = offset ∧ CellAt usable usableSize kind cell := by
  simp only [readCell?, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, pure,
    Option.some.injEq]
  constructor
  · rintro ⟨child, hc, e, k, hk, rfl⟩
    exact ⟨rfl, hc, (readKey?_eq_some_iff _ _ _ _ _ _).mp hk⟩
  · rintro ⟨rfl, hc, hk⟩
    exact ⟨cell.leftChild, hc, cell.keyEnd, cell.key,
      (readKey?_eq_some_iff _ _ _ _ _ _).mpr hk, rfl⟩

theorem kindOfInteriorByte?_eq_some_iff (byte : UInt8) (kind : LeafKind) :
    kindOfInteriorByte? byte.toNat = some kind ↔ byte = UInt8.ofNat kind.interiorTypeByte := by
  constructor
  · intro h
    have : byte.toNat = kind.interiorTypeByte := by
      cases kind <;>
        (unfold kindOfInteriorByte? at h; split at h <;> simp_all [LeafKind.interiorTypeByte])
    rw [← this, UInt8.ofNat_toNat]
  · rintro rfl
    cases kind <;> rfl

/-- The cells of a node, read through their pointers, are its cells exactly when
the pointers and the cells agree with the contract. -/
private theorem cells_iff (usable : File.View) (usableSize header count : Nat)
    (kind : LeafKind) (cells : List Interior.Cell) :
    (List.range count).mapM (fun i => do
        readCell? usable usableSize kind (← usable.be? (header + 12 + 2 * i) 2)) = some cells ↔
      cells.length = count ∧
        (∀ i (h : i < cells.length), usable.be? (header + 12 + 2 * i) 2 = some cells[i].offset) ∧
        ∀ cell ∈ cells, CellAt usable usableSize kind cell := by
  rw [mapM_range_eq_some_iff]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, readCell?_eq_some_iff,
    List.forall_mem_iff_getElem]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨o, ho, rfl, _⟩ := h i hi
      exact ho
    · obtain ⟨_, _, _, hc⟩ := h i hi
      exact hc
  · rintro ⟨hl, hp, hc⟩
    exact ⟨hl, fun i hi => ⟨_, hp i hi, rfl, hc i hi⟩⟩

theorem read?_eq_some_iff (page : File.View) (usableSize number : Nat) (node : Node) :
    read? page usableSize number = some node ↔ NodeAt page usableSize number node := by
  unfold read?
  split
  · next hu =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
    constructor
    · rintro ⟨byte, hb, kind, hk, free, hf, count, hn, start, hs, frag, hg, right, hr, cells,
        hc, rfl⟩
      obtain ⟨hl, hp, hcs⟩ := (cells_iff _ _ _ _ _ _).mp hc
      exact ⟨hu, (kindOfInteriorByte?_eq_some_iff _ _).mp hk ▸ hb, hf, hl ▸ hn, hs, hg, hr,
        hp, hcs, rfl⟩
    · intro at_
      refine ⟨_, at_.type, node.kind, ?_, _, at_.firstFreeblock, _, at_.cellCount, _,
        at_.contentStart, _, at_.fragmented, _, at_.rightChild, node.cells,
        (cells_iff _ _ _ _ _ _).mpr ⟨rfl, at_.pointers, at_.cells⟩, ?_⟩
      · exact (kindOfInteriorByte?_eq_some_iff _ _).mpr rfl
      · rw [← at_.reservedTail]
  · next hu =>
    simp only [reduceCtorEq, false_iff]
    exact fun at_ => hu at_.usable

end Silmaril.Proofs.Formats.Sqlite.Integrity.Interior
