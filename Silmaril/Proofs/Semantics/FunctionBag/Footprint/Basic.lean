module

public import Silmaril.Semantics.FunctionBag.Footprint.Defs
import Mathlib.Data.List.Nodup

public section
namespace Silmaril.Semantics.FunctionBag.Footprint.Proofs

theorem mem_footprint_definitions {ABI Effect Body Residual : Type} {s : Shape ABI Effect}
    (bag : Bag s Body Residual) (key : FunctionId → Body → Option String) (d : DefinitionKey) :
    d ∈ (bag.footprint key).definitions ↔
      ∃ h : d.member ∈ s.members, key d.member (bag.body ⟨d.member, h⟩) = some d.symbol := by
  rcases d with ⟨symbol, member⟩
  simp only [Bag.footprint, List.mem_filterMap, List.mem_attach, true_and, Subtype.exists,
    Option.map_eq_some_iff, DefinitionKey.mk.injEq]
  constructor
  · rintro ⟨_, h, _, observed, rfl, rfl⟩
    exact ⟨h, observed⟩
  · rintro ⟨h, observed⟩
    exact ⟨member, h, symbol, observed, rfl, rfl⟩

variable {ABI Effect Place : Type} [DecidableEq ABI] [DecidableEq Effect]
variable {left right upper : Footprint ABI Effect}

private theorem mem_mergeRows {Row : Type} [DecidableEq Row] {row : Row}
    {l r : List Row} : row ∈ mergeRows l r ↔ row ∈ l ∨ row ∈ r := by
  by_cases h : row ∈ l <;> simp [mergeRows, h]

private theorem mergeRows_subset_iff {Row : Type} [DecidableEq Row]
    {l r u : List Row} : mergeRows l r ⊆ u ↔ l ⊆ u ∧ r ⊆ u := by
  constructor
  · intro h
    exact ⟨fun _ hx => h (mem_mergeRows.mpr (.inl hx)),
      fun _ hx => h (mem_mergeRows.mpr (.inr hx))⟩
  · rintro ⟨hl, hr⟩ _ hx
    exact (mem_mergeRows.mp hx).elim (fun h => hl h) (fun h => hr h)

theorem merge_subset_iff :
    (left.merge right).Subset upper ↔ left.Subset upper ∧ right.Subset upper := by
  simp only [Subset, merge, mergeRows_subset_iff]
  tauto

private theorem nodup_keys {Row Key : Type} [DecidableEq Row] {l r u : List Row}
    (key : Row → Key) (hl : (l.map key).Nodup) (hr : (r.map key).Nodup)
    (hu : (u.map key).Nodup) (lu : l ⊆ u) (ru : r ⊆ u) :
    ((mergeRows l r).map key).Nodup := by
  rw [mergeRows, List.map_append, List.nodup_append]
  refine ⟨hl, hr.sublist (List.filter_sublist.map _), ?_⟩
  intro a ha b hb eq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hyr, hynl⟩ := List.mem_filter.mp hy
  have same := List.inj_on_of_nodup_map hu (lu hx) (ru hyr) eq
  exact (of_decide_eq_true hynl) (same ▸ hx)

private theorem merge_valid (lv : left.Valid) (rv : right.Valid) (uv : upper.Valid)
    (lu : left.Subset upper) (ru : right.Subset upper) : (left.merge right).Valid := by
  obtain ⟨_, defs, _, exports, wires, _⟩ := merge_subset_iff.mpr ⟨lu, ru⟩
  obtain ⟨⟨lm, li, lo, lwEnds, liEnds, loEnds⟩, ldNames, ldMembers, ldEnds, _, _, _⟩ := lv
  obtain ⟨⟨rm, ri, ro, rwEnds, riEnds, roEnds⟩, rdNames, rdMembers, rdEnds, _, _, _⟩ := rv
  obtain ⟨⟨um, ui, uo, _, _, _⟩, udNames, udMembers, _, owners, offers, targets⟩ := uv
  obtain ⟨luMembers, luDefs, luImports, luExports, _, _⟩ := lu
  obtain ⟨ruMembers, ruDefs, ruImports, ruExports, _, _⟩ := ru
  have memberKeys := nodup_keys id (by simpa using lm) (by simpa using rm)
    (by simpa using um) luMembers ruMembers
  refine ⟨⟨by simpa [merge] using memberKeys,
    nodup_keys (·.cut.name) li ri ui luImports ruImports,
    nodup_keys (·.cut.name) lo ro uo luExports ruExports, ?_, ?_, ?_⟩,
    nodup_keys DefinitionKey.symbol ldNames rdNames udNames luDefs ruDefs,
    nodup_keys DefinitionKey.member ldMembers rdMembers udMembers luDefs ruDefs, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases mem_mergeRows.mp hw with hw | hw
    · obtain ⟨hc, ht⟩ := lwEnds w hw
      exact ⟨mem_mergeRows.mpr (.inl hc), mem_mergeRows.mpr (.inl ht)⟩
    · obtain ⟨hc, ht⟩ := rwEnds w hw
      exact ⟨mem_mergeRows.mpr (.inr hc), mem_mergeRows.mpr (.inr ht)⟩
  · intro i hi
    rcases mem_mergeRows.mp hi with hi | hi
    · obtain ⟨hc, he⟩ := liEnds i hi
      exact ⟨mem_mergeRows.mpr (.inl hc), fun e h => mem_mergeRows.mpr (.inl (he e h))⟩
    · obtain ⟨hc, he⟩ := riEnds i hi
      exact ⟨mem_mergeRows.mpr (.inr hc), fun e h => mem_mergeRows.mpr (.inr (he e h))⟩
  · intro o ho
    rcases mem_mergeRows.mp ho with ho | ho
    · obtain ⟨ht, he⟩ := loEnds o ho
      exact ⟨mem_mergeRows.mpr (.inl ht), fun e h => mem_mergeRows.mpr (.inl (he e h))⟩
    · obtain ⟨ht, he⟩ := roEnds o ho
      exact ⟨mem_mergeRows.mpr (.inr ht), fun e h => mem_mergeRows.mpr (.inr (he e h))⟩
  · intro d hd
    exact mem_mergeRows.mpr ((mem_mergeRows.mp hd).imp (ldEnds d) (rdEnds d))
  · intro d hd o ho
    exact owners d (defs hd) o (exports ho)
  · intro o ho p hp
    exact offers o (exports ho) p (exports hp)
  · intro w hw v hv
    exact targets w (wires hw) v (wires hv)

theorem compatible_iff (lv : left.Valid) (rv : right.Valid) :
    left.Compatible right ↔ ∃ upper, upper.Valid ∧ left.Subset upper ∧ right.Subset upper := by
  constructor
  · intro h
    have viewRefl : (left.merge right).Subset (left.merge right) :=
      ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩
    exact ⟨left.merge right, h.2.2, merge_subset_iff.mp viewRefl⟩
  · rintro ⟨_, uv, lu, ru⟩
    exact ⟨lv, rv, merge_valid lv rv uv lu ru⟩

theorem no_cross_binding (disjoint : left.Disjoint right) {b : Binding ABI Effect}
    (fromLeft : b.required ∈ left.shape.imports) (fromRight : b.offered ∈ right.shape.exports) :
    ¬ b.Compatible (left.merge right).shape := by
  intro checked
  have demanded : b.required.symbol ∈ left.symbols := by
    simp [symbols, List.mem_map_of_mem fromLeft]
  have offered : b.offered.symbol ∈ right.symbols := by
    simp [symbols, List.mem_map_of_mem fromRight]
  exact disjoint.2 _ demanded (checked.2.2.2.1.symm ▸ offered)

theorem link?_eq_some_iff {joined : Join left right} {policy : LinkPolicy ABI Effect Place}
    [DecidablePred policy.permits] {placement : Place} {bindings : List (Binding ABI Effect)}
    [Decidable (policy.placed placement bindings)] {linked : Linked joined policy} :
    joined.link? policy placement bindings = some linked ↔
      linked.witness.bindings = bindings ∧ linked.witness.placement = placement := by
  constructor
  · unfold Join.link?
    split
    · dsimp only
      split
      · intro h
        cases Option.some.inj h
        exact ⟨rfl, rfl⟩
      · simp
    · simp
  · obtain ⟨⟨bs, addr, checked, permits, placed⟩, valid⟩ := linked
    rintro ⟨rfl, rfl⟩
    unfold Join.link?
    split
    · exact dite_eq_left valid
    · rename_i rejected
      exact False.elim (rejected ⟨checked, permits, placed⟩)

end Silmaril.Semantics.FunctionBag.Footprint.Proofs
