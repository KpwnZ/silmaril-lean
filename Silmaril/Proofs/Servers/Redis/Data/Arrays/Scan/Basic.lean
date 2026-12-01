module

public import Silmaril.Servers.Redis.Data.Arrays.Scan.Defs
import Silmaril.Servers.Redis.Data.Arrays.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Arrays.Scan

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Arrays
open Silmaril.Servers.Redis.Data.Arrays.Scan

/-! ## Argument checks -/

theorem parseIndex_error {value : Int} {reason : Arrays.Error}
    (h : parseIndex value = .error reason) : reason = .invalidIndex := by
  unfold parseIndex at h
  split at h <;> (dsimp only at h; split at h <;> simp_all)

theorem parseIndex_nat {index : Nat} (h : index < indexLimit) :
    parseIndex (index : Int) = .ok index := by
  unfold parseIndex indexLimit at *
  have h1 : ¬ ((index : Int) < -(2 ^ 63)) := by omega
  simp only [h1, ↓reduceIte]
  have h2 : ((index : Int) ≤ -(2 ^ 64) || decide ((index : Int) < 0) ||
      decide (((2 ^ 64 - 1 : Nat) : Int) ≤ (index : Int))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le, not_lt]; omega
  simp only [h2, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast]

theorem checkLimit_some_eq_ok (count : Int) (remaining : Nat) :
    checkLimit (some count) = .ok (some remaining) ↔
      0 < count ∧ count < 2 ^ 63 ∧ remaining = count.toNat := by
  by_cases h1 : count < -(2 ^ 63) ∨ 2 ^ 63 ≤ count
  · simp only [checkLimit, h1, ↓reduceIte]
    exact ⟨fun h => (nomatch h), fun ⟨a, b, _⟩ => by omega⟩
  · by_cases h2 : count ≤ 0
    · simp only [checkLimit, h1, h2, ↓reduceIte]
      exact ⟨fun h => (nomatch h), fun ⟨a, _, _⟩ => by omega⟩
    · simp only [checkLimit, h1, h2, ↓reduceIte]
      constructor
      · intro h; cases h; exact ⟨by omega, by omega, rfl⟩
      · rintro ⟨_, _, rfl⟩; rfl

theorem checkLimit_error {limit : Option Int} {reason : Scan.Error}
    (h : checkLimit limit = .error reason) :
    ∃ count, limit = some count ∧
      (reason = .invalidInteger ∧ (count < -(2 ^ 63) ∨ 2 ^ 63 ≤ count) ∨
        reason = .limitNotPositive ∧ -(2 ^ 63) ≤ count ∧ count ≤ 0) := by
  cases limit with
  | none => simp [checkLimit] at h
  | some count =>
    refine ⟨count, rfl, ?_⟩
    unfold checkLimit at h
    by_cases h1 : count < -(2 ^ 63) ∨ 2 ^ 63 ≤ count
    · simp only [h1, ↓reduceIte, Except.error.injEq] at h
      exact Or.inl ⟨h.symm, h1⟩
    · by_cases h2 : count ≤ 0
      · simp only [h1, h2, ↓reduceIte, Except.error.injEq] at h
        exact Or.inr ⟨h.symm, by omega, h2⟩
      · simp only [h1, h2, ↓reduceIte] at h
        exact nomatch h

/-! ## Check order -/

theorem scan_start_error (store : Store) (key : Key) {start : Int} (stop : Int)
    (limit : Option Int) {reason : Arrays.Error} (h : parseIndex start = .error reason) :
    scan store key start stop limit = .error (.base reason) := by
  simp [scan, h, Except.mapError, bind, Except.bind]

theorem scan_stop_error (store : Store) (key : Key) {start stop : Int} (limit : Option Int)
    {first : Nat} {reason : Arrays.Error} (hs : parseIndex start = .ok first)
    (h : parseIndex stop = .error reason) :
    scan store key start stop limit = .error (.base reason) := by
  simp [scan, hs, h, Except.mapError, bind, Except.bind]

theorem scan_limit_error (store : Store) (key : Key) {start stop : Int} {limit : Option Int}
    {first last : Nat} {reason : Scan.Error} (hs : parseIndex start = .ok first)
    (ht : parseIndex stop = .ok last) (h : checkLimit limit = .error reason) :
    scan store key start stop limit = .error reason := by
  simp [scan, hs, ht, h, Except.mapError, bind, Except.bind]

theorem scan_ok_args {store : Store} {key : Key} {start stop : Int} {limit : Option Int}
    {first last : Nat} {remaining : Option Nat} (hs : parseIndex start = .ok first)
    (ht : parseIndex stop = .ok last) (hl : checkLimit limit = .ok remaining) :
    scan store key start stop limit =
      match store key with
      | none => .ok (.array [])
      | some (.array array) =>
        .ok (.array ((truncate remaining (window array first last)).map pairReply))
      | some _ => .error (.base .wrongType) := by
  cases hk : store key with
  | none =>
    cases remaining <;> simp [scan, hs, ht, hl, Except.mapError, bind, Except.bind,
      execute.lookup, hk, pure, Except.pure, window, truncate]
  | some value =>
    cases value <;> simp [scan, hs, ht, hl, Except.mapError, bind, Except.bind, execute.lookup,
      hk, pure, Except.pure]

/-! ## Traversal -/

theorem mem_window (array : SparseArray) (start stop : Nat) (entry : Nat × Bytes) :
    entry ∈ window array start stop ↔
      entry ∈ array.entries ∧ min start stop ≤ entry.1 ∧ entry.1 ≤ max start stop := by
  unfold window
  split <;> simp [List.mem_filter]

private theorem pairwise_filter_lt (array : SparseArray) (start stop : Nat)
    (hv : Valid array) :
    (array.entries.filter fun entry =>
      min start stop ≤ entry.1 && entry.1 ≤ max start stop).Pairwise
        (fun left right => left.1 < right.1) :=
  hv.2.1.filter _

theorem window_ascending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : start ≤ stop) :
    (window array start stop).Pairwise (fun left right => left.1 < right.1) := by
  unfold window
  simp only [h, ↓reduceIte]
  exact pairwise_filter_lt array start stop hv

theorem window_descending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : stop < start) :
    (window array start stop).Pairwise (fun left right => right.1 < left.1) := by
  unfold window
  simp only [Nat.not_le.mpr h, ↓reduceIte, List.pairwise_reverse]
  exact pairwise_filter_lt array start stop hv

/-- Two lists ordered strictly by index with the same members are equal. -/
theorem eq_of_mem_iff : ∀ {left right : List (Nat × Bytes)},
    left.Pairwise (fun a b => a.1 < b.1) → right.Pairwise (fun a b => a.1 < b.1) →
      (∀ entry, entry ∈ left ↔ entry ∈ right) → left = right
  | [], [], _, _, _ => rfl
  | [], q :: _, _, _, h => by simpa using (h q).2 (by simp)
  | p :: _, [], _, _, h => by simpa using (h p).1 (by simp)
  | p :: left, q :: right, hl, hr, h => by
    rw [List.pairwise_cons] at hl hr
    have hpq : p = q := by
      rcases List.mem_cons.mp ((h p).1 (by simp)) with e | hp
      · exact e
      rcases List.mem_cons.mp ((h q).2 (by simp)) with e | hq
      · exact e.symm
      have := hr.1 p hp
      have := hl.1 q hq
      omega
    subst hpq
    congr 1
    refine eq_of_mem_iff hl.2 hr.2 fun entry => ⟨fun he => ?_, fun he => ?_⟩
    · rcases List.mem_cons.mp ((h entry).1 (by simp [he])) with e | e
      · subst e; have := hl.1 _ he; omega
      · exact e
    · rcases List.mem_cons.mp ((h entry).2 (by simp [he])) with e | e
      · subst e; have := hr.1 _ he; omega
      · exact e

/-- The ascending traversal is the only ascending list of exactly the occupied pairs in
range. -/
theorem window_unique_ascending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : start ≤ stop) {pairs : List (Nat × Bytes)}
    (members : ∀ entry, entry ∈ pairs ↔
      entry ∈ array.entries ∧ start ≤ entry.1 ∧ entry.1 ≤ stop)
    (ordered : pairs.Pairwise (fun left right => left.1 < right.1)) :
    pairs = window array start stop := by
  refine eq_of_mem_iff ordered (window_ascending hv h) fun entry => ?_
  rw [members, mem_window, Nat.min_eq_left h, Nat.max_eq_right h]

/-- The descending traversal is the only descending list of exactly the occupied pairs in
range. -/
theorem window_unique_descending {array : SparseArray} {start stop : Nat} (hv : Valid array)
    (h : stop < start) {pairs : List (Nat × Bytes)}
    (members : ∀ entry, entry ∈ pairs ↔
      entry ∈ array.entries ∧ stop ≤ entry.1 ∧ entry.1 ≤ start)
    (ordered : pairs.Pairwise (fun left right => right.1 < left.1)) :
    pairs = window array start stop := by
  have hw := window_descending hv h
  rw [← List.reverse_inj]
  refine eq_of_mem_iff (List.pairwise_reverse.mpr ordered) (List.pairwise_reverse.mpr hw)
    fun entry => ?_
  rw [List.mem_reverse, List.mem_reverse, members, mem_window,
    Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h)]

/-- Reversing the endpoints reverses the traversal. -/
theorem window_swap (array : SparseArray) {start stop : Nat} (h : start ≠ stop) :
    window array stop start = (window array start stop).reverse := by
  unfold window
  rw [Nat.min_comm stop start, Nat.max_comm stop start]
  by_cases hs : start ≤ stop
  · have : ¬ stop ≤ start := by omega
    simp [hs, this]
  · have : stop ≤ start := by omega
    simp [hs, this]

/-! ## Agreement with ARGET -/

theorem lookup_eq_some_iff : ∀ {entries : List (Nat × Bytes)},
    entries.Pairwise (fun left right => left.1 < right.1) →
      ∀ (index : Nat) (value : Bytes),
        entries.lookup index = some value ↔ (index, value) ∈ entries
  | [], _, _, _ => by simp [List.lookup]
  | (i, v) :: rest, h, index, value => by
    rw [List.pairwise_cons] at h
    by_cases hi : index = i
    · subst hi
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, List.mem_cons,
        Prod.mk.injEq, true_and]
      constructor
      · intro e; exact Or.inl e.symm
      · rintro (e | e)
        · exact e.symm
        · have := h.1 _ e; simp at this
    · have hb : (index == i) = false := by simpa using hi
      simp only [List.lookup, hb, List.mem_cons, Prod.mk.injEq, hi, false_and, false_or]
      exact lookup_eq_some_iff h.2 index value

theorem readSlot_eq_bulk_iff {array : SparseArray} (hv : Valid array) (index : Nat)
    (value : Bytes) :
    execute.readSlot array index = .bulk value ↔ (index, value) ∈ array.entries := by
  unfold execute.readSlot
  rw [← lookup_eq_some_iff hv.2.1]
  cases array.entries.lookup index <;> simp [Option.elim]

theorem readSlot_eq_null_iff {array : SparseArray} (hv : Valid array) (index : Nat) :
    execute.readSlot array index = .null ↔ ∀ value, (index, value) ∉ array.entries := by
  unfold execute.readSlot
  simp only [← lookup_eq_some_iff hv.2.1]
  cases array.entries.lookup index <;> simp [Option.elim]

theorem arget_present {store : Store} {key : Key} {array : SparseArray}
    (present : store key = some (.array array)) {index : Nat} (h : index < indexLimit) :
    Arrays.step store (.arget key index) = (.ok (execute.readSlot array index), store) := by
  simp [Arrays.step, Arrays.execute, Arrays.execute.lookup, present, parseIndex_nat h, bind,
    Except.bind, pure, Except.pure]

theorem mem_window_iff_readSlot {array : SparseArray} (hv : Valid array) (start stop : Nat)
    (index : Nat) (value : Bytes) :
    (index, value) ∈ window array start stop ↔
      min start stop ≤ index ∧ index ≤ max start stop ∧
        execute.readSlot array index = .bulk value := by
  rw [mem_window, readSlot_eq_bulk_iff hv]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨a, b, c⟩ => ⟨c, a, b⟩⟩

/-- From `0` to the largest index, the traversal is every occupied pair, ascending. -/
theorem window_full {array : SparseArray} (hv : Valid array) :
    window array 0 (indexLimit - 1) = array.entries := by
  unfold window
  simp only [Nat.zero_le, ↓reduceIte, Nat.zero_min, Nat.zero_max]
  refine List.filter_eq_self.mpr fun entry he => ?_
  have := hv.2.2 entry he
  simp only [decide_true, Bool.true_and, decide_eq_true_eq]
  omega

/-! ## LIMIT -/

theorem truncate_prefix (limit : Option Nat) (pairs : List (Nat × Bytes)) :
    truncate limit pairs <+: pairs := by
  cases limit with
  | none => exact List.prefix_refl pairs
  | some count => exact List.take_prefix count pairs

theorem truncate_length (count : Nat) (pairs : List (Nat × Bytes)) :
    (truncate (some count) pairs).length = min count pairs.length :=
  List.length_take

theorem truncate_of_length_le {count : Nat} {pairs : List (Nat × Bytes)}
    (h : pairs.length ≤ count) : truncate (some count) pairs = pairs :=
  List.take_of_length_le h

/-- A valid LIMIT keeps the first `count` pairs of the reply without LIMIT, and every error
stays the same. -/
theorem scan_limit (store : Store) (key : Key) (start stop : Int) {count : Int}
    (pos : 0 < count) (fits : count < 2 ^ 63) :
    scan store key start stop (some count) =
      match scan store key start stop none with
      | .ok (.array pairs) => .ok (.array (pairs.take count.toNat))
      | other => other := by
  have hl : checkLimit (some count) = .ok (some count.toNat) :=
    (checkLimit_some_eq_ok count count.toNat).mpr ⟨pos, fits, rfl⟩
  have hn : checkLimit none = .ok none := rfl
  cases hs : parseIndex start with
  | error reason => simp [scan_start_error _ _ _ _ hs]
  | ok first =>
    cases ht : parseIndex stop with
    | error reason => simp [scan_stop_error _ _ _ hs ht]
    | ok last =>
      rw [scan_ok_args hs ht hl, scan_ok_args hs ht hn]
      cases hk : store key with
      | none => simp
      | some value =>
        cases value <;> simp [truncate, List.map_take]

/-! ## Steps -/

theorem step_base_ok (store : Store) (command : Arrays.Command) (reply : Reply) :
    (Scan.step store (.base command)).1 = .ok reply ↔ (Arrays.step store command).1 = .ok reply := by
  simp only [Scan.step]
  cases Arrays.step store command with
  | mk response next => cases response <;> simp [Except.mapError]

theorem step_base_error (store : Store) (command : Arrays.Command) (reason : Arrays.Error) :
    (Scan.step store (.base command)).1 = .error (.base reason) ↔
      (Arrays.step store command).1 = .error reason := by
  simp only [Scan.step]
  cases Arrays.step store command with
  | mk response next => cases response <;> simp [Except.mapError]

theorem step_base_error_base {store : Store} {command : Arrays.Command} {reason : Scan.Error}
    (h : (Scan.step store (.base command)).1 = .error reason) :
    ∃ base, reason = .base base := by
  simp only [Scan.step] at h
  cases hs : Arrays.step store command with
  | mk response next =>
    rw [hs] at h
    cases response with
    | ok => simp [Except.mapError] at h
    | error base =>
      simp only [Except.mapError, Except.error.injEq] at h
      exact ⟨base, h.symm⟩

theorem error_preserves_store {store next : Store} {command : Scan.Command} {reason : Scan.Error}
    (h : Scan.step store command = (.error reason, next)) : next = store := by
  cases command with
  | base command =>
    simp only [Scan.step] at h
    cases hs : Arrays.step store command with
    | mk response after =>
      rw [hs] at h
      cases response with
      | ok => simp [Except.mapError] at h
      | error base =>
        simp only [Except.mapError, Prod.mk.injEq, Except.error.injEq] at h
        rw [← h.2]
        exact Arrays.error_preserves_store hs
  | arscan => simp only [Scan.step, Prod.mk.injEq] at h; exact h.2.symm

end Silmaril.Proofs.Servers.Redis.Data.Arrays.Scan

end
