module
public import Silmaril.Formats.Sqlite.Attach.Defs
import Init.Data.List.Nat.Erase
import Init.Data.List.Nat.Modify

public section
namespace Silmaril.Proofs.Formats.Sqlite.Attach

open Silmaril.Formats.Sqlite.Attach

/-! ## `findFrom` -/

theorem findFrom_spec (p : Nat → Slot → Bool) :
    ∀ (i : Nat) (l : List Slot) {j : Nat} {s : Slot}, findFrom p i l = some (j, s) →
      i ≤ j ∧ l[j - i]? = some s ∧ p j s = true
  | _, [], _, _, h => by simp [findFrom] at h
  | i, x :: xs, j, s, h => by
    unfold findFrom at h
    split at h
    · cases h; simp_all
    · obtain ⟨hij, hget, hp⟩ := findFrom_spec p (i + 1) xs h
      refine ⟨by omega, ?_, hp⟩
      have : j - i = (j - (i + 1)) + 1 := by omega
      rw [this]; simpa using hget

theorem findFrom_eq_none (p : Nat → Slot → Bool) :
    ∀ (i : Nat) (l : List Slot), findFrom p i l = none ↔
      ∀ (k : Nat) (s : Slot), l[k]? = some s → p (i + k) s = false
  | _, [] => by simp [findFrom]
  | i, x :: xs => by
    unfold findFrom
    split
    · simp only [reduceCtorEq, false_iff]
      intro h; have := h 0 x (by simp); simp_all
    · rw [findFrom_eq_none p (i + 1) xs]
      constructor
      · intro h k s hk
        cases k with
        | zero => simp at hk; subst hk; simpa using ‹¬p i x = true›
        | succ k => have := h k s (by simpa using hk); rwa [show i + (k + 1) = i + 1 + k by omega]
      · intro h k s hk
        have := h (k + 1) s (by simpa using hk); rwa [show i + 1 + k = i + (k + 1) by omega]

theorem findFrom_append_of_some (p : Nat → Slot → Bool) :
    ∀ (i : Nat) (l₁ l₂ : List Slot) {r : Nat × Slot}, findFrom p i l₁ = some r →
      findFrom p i (l₁ ++ l₂) = some r
  | _, [], _, _, h => by simp [findFrom] at h
  | i, x :: xs, l₂, r, h => by
    simp only [List.cons_append, findFrom] at h ⊢
    split <;> simp_all [findFrom_append_of_some p (i + 1) xs l₂]

theorem findFrom_append_of_none (p : Nat → Slot → Bool) :
    ∀ (i : Nat) (l₁ l₂ : List Slot), findFrom p i l₁ = none →
      findFrom p i (l₁ ++ l₂) = findFrom p (i + l₁.length) l₂
  | _, [], _, _ => by simp
  | i, x :: xs, l₂, h => by
    simp only [List.cons_append, findFrom] at h ⊢
    split
    · simp_all
    · simp_all only [Bool.false_eq_true, ↓reduceIte]
      rw [findFrom_append_of_none p (i + 1) xs l₂ h]
      simp [Nat.add_assoc, Nat.add_comm 1]

/-! ## Well-formedness -/

theorem open_wf (src : Source) (contents : Schema) (limit : Nat) :
    (Conn.open src contents limit).WF where
  main := ⟨_, rfl, rfl⟩
  temp := ⟨_, rfl, rfl⟩
  names := by simp [Conn.open]; decide +kernel
  mainAlias := by
    intro k s hk h
    match k, h with
    | 1, h => simp [Conn.open] at h; subst h; decide +kernel
  attachedOpen := by
    intro k s hk h
    match k, h with
    | k + 2, h => simp [Conn.open] at h
  handles := by simp [Conn.open]
  fresh := by simp [Conn.open]

def newSlot (c : Conn) (src : Source) (n : String) (x : Schema) : Slot :=
  { name := n, source := src, handle := c.nextHandle, schema := x }

theorem attach_eq_ok {c c' : Conn} {src : Source} {n : String} {x : Schema} :
    attach c src n x = .ok c' ↔
      c.slots.length < c.limit + 2 ∧ findFrom (fun i s => isNamed i s n) 0 c.slots = none ∧
      c' = { c with slots := c.slots ++ [newSlot c src n x], nextHandle := c.nextHandle + 1 } := by
  unfold attach newSlot
  by_cases h₁ : c.limit + 2 ≤ c.slots.length
  · simp only [h₁, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro h; omega
  · by_cases h₂ : (findFrom (fun i s => isNamed i s n) 0 c.slots).isSome
    · simp only [h₁, h₂, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro _ h; simp [h] at h₂
    · simp only [h₁, h₂, ↓reduceIte, Bool.false_eq_true, Except.ok.injEq]
      simp only [Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at h₂
      constructor
      · rintro rfl; exact ⟨by omega, h₂, rfl⟩
      · rintro ⟨-, -, rfl⟩; rfl

theorem attach_slots {c c' : Conn} {src : Source} {n : String} {x : Schema}
    (h : attach c src n x = .ok c') :
    c'.slots = c.slots ++ [{ name := n, source := src, handle := c.nextHandle, schema := x }] := by
  obtain ⟨-, -, rfl⟩ := attach_eq_ok.1 h; rfl

theorem not_named_of_attach {c c' : Conn} {src : Source} {n : String} {x : Schema}
    (h : attach c src n x = .ok c') :
    (∀ s ∈ c.slots, fold s.name ≠ fold n) ∧ (2 ≤ c.slots.length → fold n ≠ fold "main") ∧
      c.slots.length < c.limit + 2 := by
  obtain ⟨hlen, hnone, -⟩ := attach_eq_ok.1 h
  have hn := (findFrom_eq_none _ 0 c.slots).1 hnone
  refine ⟨?_, ?_, hlen⟩
  · intro s hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have := hn k _ (List.getElem?_eq_getElem hk)
    simp only [isNamed, nameEq, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
    exact this.1
  · intro h2 heq
    have := hn 0 c.slots[0] (by simp)
    simp [isNamed, nameEq, heq] at this

theorem attach_wf {c c' : Conn} {src : Source} {n : String} {x : Schema}
    (wf : c.WF) (h : attach c src n x = .ok c') : c'.WF := by
  obtain ⟨hnames, hmain, -⟩ := not_named_of_attach h
  obtain ⟨-, -, rfl⟩ := attach_eq_ok.1 h
  have len2 : 2 ≤ c.slots.length := by
    obtain ⟨s, hs, -⟩ := wf.temp
    have := (List.getElem?_eq_some_iff.1 hs).1; omega
  have hmain := hmain len2
  have get : ∀ k, (c.slots ++ [newSlot c src n x])[k]? =
      if k < c.slots.length then c.slots[k]? else if k = c.slots.length then
        some (newSlot c src n x) else none := by
    intro k
    rw [List.getElem?_append]
    split
    · rfl
    · split
      · subst_vars; simp
      · simp; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s, hs, ho⟩ := wf.main
    exact ⟨s, by simp only [get]; simpa [show 0 < c.slots.length by omega, show 1 < c.slots.length by omega] using hs, ho⟩
  · obtain ⟨s, hs, ho⟩ := wf.temp
    exact ⟨s, by simp only [get]; simpa [show 0 < c.slots.length by omega, show 1 < c.slots.length by omega] using hs, ho⟩
  · refine List.pairwise_append.2 ⟨wf.names, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    simpa [newSlot] using hnames a ha
  · intro k s hk hs
    simp only [get] at hs
    split at hs
    · exact wf.mainAlias k s hk hs
    · split at hs
      · cases hs; exact hmain
      · cases hs
  · intro k s hk hs
    simp only [get] at hs
    split at hs
    · exact wf.attachedOpen k s hk hs
    · split at hs
      · cases hs; rfl
      · cases hs
  · refine List.pairwise_append.2 ⟨wf.handles, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    have := wf.fresh a ha; simp only [newSlot]; omega
  · intro s hs
    simp only [List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · have := wf.fresh s hs; simp only; omega
    · simp [newSlot]

theorem detach_eq_ok {c c' : Conn} {n : String} :
    detach c n = .ok c' ↔ ∃ i s, findFrom (fun i s => s.opened && isNamed i s n) 0 c.slots =
      some (i, s) ∧ 2 ≤ i ∧ s.txn = .none ∧ s.inBackup = false ∧
      c' = { c with slots := c.slots.eraseIdx i } := by
  unfold detach
  cases hf : findFrom (fun i s => s.opened && isNamed i s n) 0 c.slots with
  | none => simp
  | some r =>
    obtain ⟨i, s⟩ := r
    constructor
    · intro h
      simp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i h₁ h₂
          cases h
          refine ⟨i, s, rfl, by omega, ?_, ?_, rfl⟩ <;>
            simp_all [Bool.or_eq_true, bne_iff_ne]
    · rintro ⟨j, t, hjt, hj, ht, hb, rfl⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hjt
      obtain ⟨rfl, rfl⟩ := hjt
      simp [show ¬ i < 2 by omega, ht, hb]

theorem detach_wf {c c' : Conn} {n : String} (wf : c.WF) (h : detach c n = .ok c') : c'.WF := by
  obtain ⟨i, s, -, hi, -, -, rfl⟩ := detach_eq_ok.1 h
  have get : ∀ k, (c.slots.eraseIdx i)[k]? = if k < i then c.slots[k]? else c.slots[k + 1]? := by
    intro k; rw [List.getElem?_eraseIdx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s, hs, ho⟩ := wf.main
    exact ⟨s, by rw [get]; simpa [show 0 < i by omega, show 1 < i by omega] using hs, ho⟩
  · obtain ⟨s, hs, ho⟩ := wf.temp
    exact ⟨s, by rw [get]; simpa [show 0 < i by omega, show 1 < i by omega] using hs, ho⟩
  · exact wf.names.sublist (List.eraseIdx_sublist _ _)
  · intro k s hk hs
    rw [get] at hs
    split at hs
    · exact wf.mainAlias k s hk hs
    · exact wf.mainAlias (k + 1) s (by omega) hs
  · intro k s hk hs
    rw [get] at hs
    split at hs
    · exact wf.attachedOpen k s hk hs
    · exact wf.attachedOpen (k + 1) s (by omega) hs
  · exact wf.handles.sublist (List.eraseIdx_sublist _ _)
  · exact fun s hs => wf.fresh s (List.mem_of_mem_eraseIdx hs)

/-! ## Reserved names and the attach/detach round trip -/

theorem findFrom_isSome_of_getElem? {p : Nat → Slot → Bool} {i : Nat} {l : List Slot} {k : Nat}
    {s : Slot} (hk : l[k]? = some s) (hp : p (i + k) s = true) : (findFrom p i l).isSome := by
  cases h : findFrom p i l with
  | some _ => rfl
  | none => have := (findFrom_eq_none p i l).1 h k s hk; simp_all

theorem fold_main_ne_temp : fold "main" ≠ fold "temp" := by decide +kernel

theorem len_two {c : Conn} (wf : c.WF) : 2 ≤ c.slots.length := by
  obtain ⟨s, hs, -⟩ := wf.temp
  have := (List.getElem?_eq_some_iff.1 hs).1; omega

theorem attach_reserved {c : Conn} {src : Source} {n : String} {x : Schema} (wf : c.WF)
    (hlen : c.slots.length < c.limit + 2) (h : fold n = fold "main" ∨ fold n = fold "temp") :
    attach c src n x = .error .inUse := by
  unfold attach
  simp only [show ¬ c.limit + 2 ≤ c.slots.length by omega, ↓reduceIte]
  suffices (findFrom (fun i s => isNamed i s n) 0 c.slots).isSome by simp [this]
  rcases h with h | h
  · obtain ⟨s, hs, -⟩ := wf.main
    exact findFrom_isSome_of_getElem? (k := 0) hs (by simp [isNamed, nameEq, h])
  · obtain ⟨s, hs, hname⟩ := wf.temp
    exact findFrom_isSome_of_getElem? (k := 1) hs (by simp [isNamed, nameEq, h, hname])

theorem detach_main {c : Conn} {n : String} (wf : c.WF) (h : fold n = fold "main") :
    detach c n = .error .cannotDetach := by
  obtain ⟨s, hs, ho⟩ := wf.main
  obtain ⟨rest, hrest⟩ : ∃ rest, c.slots = s :: rest := by
    cases hc : c.slots with
    | nil => simp [hc] at hs
    | cons a rest => simp [hc] at hs; exact ⟨rest, by rw [hs]⟩
  simp [detach, hrest, findFrom, ho, isNamed, nameEq, h]

/-- Names other than slot 1's that `temp` cannot match. -/
theorem not_named_temp {c : Conn} {n : String} (wf : c.WF) (h : fold n = fold "temp") :
    ∀ k s, k ≠ 1 → c.slots[k]? = some s → isNamed k s n = false := by
  obtain ⟨t, ht, htn⟩ := wf.temp
  intro k s hk hs
  have hne : fold s.name ≠ fold t.name := by
    obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hs
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 ht
    have := List.pairwise_iff_getElem.1 wf.names
    rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
    · exact this k 1 hk' h1 hlt
    · exact fun e => this 1 k h1 hk' hgt e.symm
  simp only [isNamed, nameEq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff]
  refine ⟨fun e => hne (by rw [e, h, htn]), ?_⟩
  by_cases k0 : k = 0
  · exact .inr fun e => fold_main_ne_temp (e.trans h)
  · exact .inl (by simpa using k0)

theorem detach_temp {c : Conn} {n : String} (wf : c.WF) (h : fold n = fold "temp") :
    ∃ t, c.slots[1]? = some t ∧
      detach c n = .error (if t.opened then .cannotDetach else .noSuch) := by
  obtain ⟨t, ht, htn⟩ := wf.temp
  refine ⟨t, ht, ?_⟩
  have other := not_named_temp wf h
  obtain ⟨a, rest, hc⟩ : ∃ a rest, c.slots = a :: t :: rest := by
    match hc : c.slots, ht with
    | a :: t' :: rest, ht => simp at ht; exact ⟨a, rest, by rw [ht]⟩
  have ha : isNamed 0 a n = false := other 0 a (by decide) (by simp [hc])
  have hrest : findFrom (fun i s => s.opened && isNamed i s n) 2 rest = none := by
    refine (findFrom_eq_none _ 2 rest).2 fun k s hk => ?_
    have := other (2 + k) s (by omega) (by simp [hc, Nat.add_comm 2 k, hk])
    simp [this]
  have htNamed : isNamed 1 t n = true := by simp [isNamed, nameEq, h, htn]
  cases hto : t.opened <;> simp [detach, hc, findFrom, ha, htNamed, hto, hrest]

theorem detach_attach {c c' : Conn} {src : Source} {n : String} {x : Schema} (wf : c.WF)
    (h : attach c src n x = .ok c') : detach c' n = .ok { c' with slots := c.slots } := by
  obtain ⟨hlen, hnone, rfl⟩ := attach_eq_ok.1 h
  have hn := (findFrom_eq_none _ 0 c.slots).1 hnone
  have hnone' : findFrom (fun i s => s.opened && isNamed i s n) 0 c.slots = none :=
    (findFrom_eq_none _ 0 c.slots).2 fun k s hk => by
      have := hn k s hk; simp only [Nat.zero_add] at this ⊢; simp [this]
  have hfind : findFrom (fun i s => s.opened && isNamed i s n) 0 (c.slots ++ [newSlot c src n x]) =
      some (c.slots.length, newSlot c src n x) := by
    rw [findFrom_append_of_none _ _ _ _ hnone']
    simp [findFrom, newSlot, isNamed, nameEq]
  refine detach_eq_ok.2 ⟨_, _, hfind, len_two wf, rfl, rfl, ?_⟩
  rw [List.eraseIdx_append_of_length_le (Nat.le_refl _)]
  simp

/-! ## Separation and precedence -/

theorem setSchema_names (c : Conn) (j : Nat) (f : Schema → Schema) :
    (c.setSchema j f).slots.map Slot.name = c.slots.map Slot.name := by
  apply List.ext_getElem?
  intro k
  simp only [Conn.setSchema, List.getElem?_map, List.getElem?_modify]
  cases c.slots[k]? <;> simp; split <;> rfl

theorem schemaIndex?_setSchema (c : Conn) (j : Nat) (f : Schema → Schema) (db : String) :
    (c.setSchema j f).schemaIndex? db = c.schemaIndex? db := by
  have hlen : (c.setSchema j f).slots.length = c.slots.length := by simp [Conn.setSchema]
  have he : (c.setSchema j f).slots.isEmpty = c.slots.isEmpty :=
    Bool.eq_iff_iff.2 (by rw [List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, hlen])
  unfold Conn.schemaIndex?
  rw [setSchema_names, he]

theorem locateQualified_setSchema {c : Conn} {db t : String} {i j : Nat} (f : Schema → Schema)
    (hi : c.schemaIndex? db = some i) (hj : j ≠ i) :
    (c.setSchema j f).locateQualified db t = c.locateQualified db t := by
  rw [Conn.locateQualified, Conn.locateQualified, schemaIndex?_setSchema, hi]
  simp [Conn.setSchema, List.getElem?_modify, hj]

theorem schemaIndex?_lt {c : Conn} {db : String} {i : Nat} (h : c.schemaIndex? db = some i) :
    i < c.slots.length := by
  unfold Conn.schemaIndex? at h
  split at h
  · rename_i hf; cases h
    have := (List.findIdx?_eq_some_iff_getElem.1 hf).1; simpa using this
  · split at h
    · cases h; rename_i hm; simp at hm; exact List.length_pos_iff.2 hm.2
    · cases h

theorem schemaIndex?_attach {c c' : Conn} {src : Source} {n : String} {x : Schema} {db : String}
    {i : Nat} (wf : c.WF) (h : attach c src n x = .ok c') (hi : c.schemaIndex? db = some i) :
    c'.schemaIndex? db = some i := by
  obtain ⟨hnames, hmain, -⟩ := not_named_of_attach h
  obtain ⟨-, -, rfl⟩ := attach_eq_ok.1 h
  unfold Conn.schemaIndex? at hi ⊢
  simp only [List.map_append, List.map_cons, List.map_nil, List.findIdx?_append]
  split at hi
  · rename_i hf; cases hi; simp [hf]
  · rename_i hf
    split at hi
    · rename_i hm
      cases hi
      simp only [Bool.and_eq_true, beq_iff_eq, nameEq] at hm
      have : nameEq n db = false := by
        simp only [nameEq, beq_eq_false_iff_ne]; rw [hm.1]; exact hmain (len_two wf)
      have h1 : List.findIdx? (fun y => nameEq y db) [(newSlot c src n x).name] = none := by
        simp [newSlot, this]
      rw [hf, h1]
      simp [nameEq, hm.1]
    · cases hi

theorem locateQualified_attach {c c' : Conn} {src : Source} {n : String} {x : Schema}
    {db t : String} {i : Nat} (wf : c.WF) (h : attach c src n x = .ok c')
    (hi : c.schemaIndex? db = some i) : c'.locateQualified db t = c.locateQualified db t := by
  have hlt := schemaIndex?_lt hi
  have hi' := schemaIndex?_attach wf h hi
  obtain ⟨-, -, rfl⟩ := attach_eq_ok.1 h
  simp [Conn.locateQualified, hi, hi', List.getElem?_append_left hlt]

theorem findSome?_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.findSome?_cons, h a (by simp)]
    split
    · rfl
    · exact findSome?_congr fun b hb => h b (by simp [hb])

theorem searchOrder_succ {n : Nat} (h : 2 ≤ n) : searchOrder (n + 1) = searchOrder n ++ [n] := by
  simp only [searchOrder, show n + 1 - 2 = (n - 2) + 1 by omega, List.range'_concat,
    List.append_assoc]
  congr; omega

theorem lt_of_mem_searchOrder {n i : Nat} (h2 : 2 ≤ n) (h : i ∈ searchOrder n) : i < n := by
  simp only [searchOrder, List.cons_append, List.nil_append, List.mem_cons, List.mem_range'_1] at h
  omega

theorem locateUnqualified_attach {c c' : Conn} {src : Source} {n : String} {x : Schema}
    {t : String} {r : Nat × Table} (wf : c.WF) (h : attach c src n x = .ok c')
    (hr : c.locateUnqualified t = some r) : c'.locateUnqualified t = some r := by
  obtain ⟨-, -, rfl⟩ := attach_eq_ok.1 h
  have h2 := len_two wf
  unfold Conn.locateUnqualified at hr ⊢
  simp only [List.length_append, List.length_singleton, searchOrder_succ h2, List.findSome?_append]
  rw [findSome?_congr (g := fun i => (c.slots[i]?).bind fun s => (s.schema.find? t).map fun y => (i, y))]
  · simp [hr]
  · intro i hi
    rw [List.getElem?_append_left (lt_of_mem_searchOrder h2 hi)]

theorem locateUnqualified_temp {c : Conn} {t : String} {s : Slot} {y : Table}
    (hs : c.slots[1]? = some s) (hy : s.schema.find? t = some y) :
    c.locateUnqualified t = some (1, y) := by
  simp [Conn.locateUnqualified, searchOrder, hs, hy]

theorem locateUnqualified_main {c : Conn} {t : String} {s₀ s₁ : Slot} {y : Table}
    (h₁ : c.slots[1]? = some s₁) (hn : s₁.schema.find? t = none)
    (h₀ : c.slots[0]? = some s₀) (hy : s₀.schema.find? t = some y) :
    c.locateUnqualified t = some (0, y) := by
  simp [Conn.locateUnqualified, searchOrder, h₁, hn, h₀, hy]

/-! ## The equijoin -/

theorem mem_join (q : JoinQuery) (l r : Table) (row : Row) :
    row ∈ q.join l r ↔ ∃ a ∈ l.rows, ∃ b ∈ r.rows,
      (col a q.leftKey).sqlEq (col b q.rightKey) = true ∧ row = q.output a b := by
  simp only [JoinQuery.join, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, he⟩, rfl⟩; exact ⟨a, ha, b, hb, he, rfl⟩
  · rintro ⟨a, ha, b, hb, he, rfl⟩; exact ⟨a, ha, b, ⟨hb, he⟩, rfl⟩

theorem eval_qualified {c : Conn} {q : JoinQuery} {dl dr : String} (hl : q.left.schema = some dl)
    (hr : q.right.schema = some dr) :
    JoinQuery.eval c q = (do
      let (_, l) ← c.locateQualified dl q.left.table
      let (_, r) ← c.locateQualified dr q.right.table
      pure (q.join l r)) := by
  simp [JoinQuery.eval, Conn.locate, hl, hr]

theorem eval_setSchema {c : Conn} {q : JoinQuery} {dl dr : String} {i k j : Nat}
    (f : Schema → Schema) (hl : q.left.schema = some dl) (hr : q.right.schema = some dr)
    (hi : c.schemaIndex? dl = some i) (hk : c.schemaIndex? dr = some k) (hji : j ≠ i)
    (hjk : j ≠ k) : JoinQuery.eval (c.setSchema j f) q = JoinQuery.eval c q := by
  rw [eval_qualified hl hr, eval_qualified hl hr, locateQualified_setSchema f hi hji,
    locateQualified_setSchema f hk hjk]

theorem eval_attach {c c' : Conn} {src : Source} {n : String} {x : Schema} {q : JoinQuery}
    {dl dr : String} {i k : Nat} (wf : c.WF) (h : attach c src n x = .ok c')
    (hl : q.left.schema = some dl) (hr : q.right.schema = some dr)
    (hi : c.schemaIndex? dl = some i) (hk : c.schemaIndex? dr = some k) :
    JoinQuery.eval c' q = JoinQuery.eval c q := by
  rw [eval_qualified hl hr, eval_qualified hl hr, locateQualified_attach wf h hi,
    locateQualified_attach wf h hk]

/-! ## Committed writes propagate to same-file aliases -/

theorem commit_getElem? {c : Conn} {j : Nat} {s : Slot} (f : Schema → Schema)
    (hs : c.slots[j]? = some s) (k : Nat) :
    (c.commit j f).slots[k]? = (c.slots[k]?).map fun t =>
      if s.sameFile t then { t with schema := f s.schema } else t := by
  simp [Conn.commit, hs, List.getElem?_map]

theorem commit_alias {c : Conn} {j k : Nat} {s t : Slot} (f : Schema → Schema)
    (hs : c.slots[j]? = some s) (ht : c.slots[k]? = some t) (h : s.sameFile t = true) :
    (c.commit j f).slots[k]? = some { t with schema := f s.schema } := by
  simp [commit_getElem? f hs, ht, h]

theorem commit_other {c : Conn} {j k : Nat} {s t : Slot} (f : Schema → Schema)
    (hs : c.slots[j]? = some s) (ht : c.slots[k]? = some t) (h : s.sameFile t = false) :
    (c.commit j f).slots[k]? = some t := by
  simp [commit_getElem? f hs, ht, h]

theorem schemaIndex?_commit (c : Conn) (j : Nat) (f : Schema → Schema) (db : String) :
    (c.commit j f).schemaIndex? db = c.schemaIndex? db := by
  unfold Conn.commit
  split
  · rfl
  · rename_i s _
    have hn : (c.slots.map fun t => if s.sameFile t then { t with schema := f s.schema } else t).map
        Slot.name = c.slots.map Slot.name := by
      rw [List.map_map]; apply List.map_congr_left; intro t _; simp only [Function.comp]; split <;> rfl
    have he : (c.slots.map fun t => if s.sameFile t then { t with schema := f s.schema } else t).isEmpty
        = c.slots.isEmpty := by simp
    unfold Conn.schemaIndex?
    simp only
    rw [hn, he]

theorem locateQualified_commit {c : Conn} {db t : String} {i j : Nat} {s : Slot}
    (f : Schema → Schema) (hi : c.schemaIndex? db = some i) (hs : c.slots[j]? = some s)
    (hn : ∀ u, c.slots[i]? = some u → s.sameFile u = false) :
    (c.commit j f).locateQualified db t = c.locateQualified db t := by
  rw [Conn.locateQualified, Conn.locateQualified, schemaIndex?_commit, hi]
  cases hu : c.slots[i]? with
  | none => simp [commit_getElem? f hs, hu]
  | some u => simp [commit_other f hs hu (hn u hu), hu]

theorem eval_commit {c : Conn} {q : JoinQuery} {dl dr : String} {i k j : Nat} {s : Slot}
    (f : Schema → Schema) (hl : q.left.schema = some dl) (hr : q.right.schema = some dr)
    (hi : c.schemaIndex? dl = some i) (hk : c.schemaIndex? dr = some k)
    (hs : c.slots[j]? = some s) (hni : ∀ u, c.slots[i]? = some u → s.sameFile u = false)
    (hnk : ∀ u, c.slots[k]? = some u → s.sameFile u = false) :
    JoinQuery.eval (c.commit j f) q = JoinQuery.eval c q := by
  rw [eval_qualified hl hr, eval_qualified hl hr, locateQualified_commit f hi hs hni,
    locateQualified_commit f hk hs hnk]

end Silmaril.Proofs.Formats.Sqlite.Attach
