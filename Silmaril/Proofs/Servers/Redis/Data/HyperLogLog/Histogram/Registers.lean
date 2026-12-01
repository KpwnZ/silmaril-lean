module

public import Silmaril.Servers.Redis.Data.HyperLogLog.Histogram.Defs
import all Silmaril.Servers.Redis.Data.HyperLogLog.Defs
import all Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge.Defs
import all Silmaril.Servers.Redis.Data.HyperLogLog.Histogram.Defs
import Silmaril.Proofs.Servers.Redis.Data.HyperLogLog.Histogram.Buckets

public section

namespace Silmaril.Proofs.Servers.Redis.Data.HyperLogLog.Histogram

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Store)
open Silmaril.Servers.Redis.Data.HyperLogLog
open Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge
open Silmaril.Servers.Redis.Data.HyperLogLog.Histogram

/-! ## Sparse decoding -/

private def totalLength (runs : List Run) : Nat := (runs.map Run.length).sum

private theorem scanSparse_spec (allow : Bool) (remaining : Nat) (decoded : List Run) (bytes : Bytes)
    (out : List Run) (h : scanSparse allow remaining decoded bytes = some out) :
    totalLength out = totalLength decoded + remaining ∧
      ((∀ run ∈ decoded, run.rank ≤ 32) → ∀ run ∈ out, run.rank ≤ 32) := by
  fun_induction scanSparse allow remaining decoded bytes
  all_goals simp_all [totalLength]
  case case1 =>
    subst h
    refine ⟨by simp [List.map_reverse, List.sum_reverse], fun hd run hr => hd run (by simpa using hr)⟩
  case case3 =>
    rename_i _ _ ih
    exact ⟨by simp [Run.length]; omega, fun hd => ih.2 (by simp [Run.rank]) hd⟩
  case case5 =>
    rename_i _ _ ih
    exact ⟨by simp [Run.length]; omega, fun hd => ih.2 (by simp [Run.rank]) hd⟩
  case case7 =>
    subst h
    refine ⟨by simp [List.map_reverse, List.sum_reverse, Run.length], fun hd run hr => ?_⟩
    simp at hr
    rcases hr with hr | rfl
    · exact hd run hr
    · simp [Run.rank]
  case case9 =>
    rename_i ih
    have hb := UInt8.toNat_lt ‹UInt8›
    refine ⟨by simp [Run.length]; omega, fun hd => ih.2 (by simp [Run.rank]; omega) hd⟩

private theorem decodeSparse_spec {payload : Bytes} {runs : List Run}
    (h : decodeSparse registerCount [] payload = some runs) :
    totalLength runs = 16384 ∧ ∀ run ∈ runs, run.rank ≤ 32 := by
  obtain ⟨hl, hr⟩ := scanSparse_spec false _ _ _ _ h
  exact ⟨by simpa [totalLength, registerCount] using hl, hr (by simp)⟩

/-! ## Register vectors -/

private def expand (runs : List Run) : List Nat :=
  runs.flatMap fun run => List.replicate run.length run.rank

private theorem expand_length (runs : List Run) : (expand runs).length = totalLength runs := by
  induction runs with
  | nil => rfl
  | cons run rest ih => simp_all [expand, totalLength]

private theorem sparseRunHisto_getElem (h : Histo) (runs : List Run) (j : Nat) (hj : j < 64) :
    (sparseRunHisto h runs)[j] = h[j] + bucket (expand runs) j := by
  induction runs generalizing h with
  | nil => simp [sparseRunHisto, expand, bucket_nil]
  | cons run rest ih =>
    simp only [sparseRunHisto, List.foldl_cons] at ih ⊢
    rw [ih, bump_getElem _ _ _ _ hj]
    simp only [expand, List.flatMap_cons, bucket_append, bucket_replicate]
    simp only [expand] at *
    omega

private theorem sparseRunHisto_zero (runs : List Run) :
    sparseRunHisto (Vector.replicate 64 0) runs = histogram (expand runs) := by
  apply Vector.ext
  intro j hj
  rw [sparseRunHisto_getElem _ _ _ hj, histogram_getElem _ _ hj]
  simp

private theorem ranksOf_sparse (runs : List Run) (hlen : totalLength runs = 16384) :
    (ranksOf (.sparse runs)).toList = expand runs := by
  have hsize : (expand runs).length = 16384 := by rw [expand_length, hlen]
  simp only [ranksOf, Vector.toList_ofFn]
  apply List.ext_getElem
  · rw [List.length_ofFn, hsize]; rfl
  · intro i h1 h2
    have h1' : i < (expand runs).toArray.size := by
      have : i < registerCount := by simpa only [List.length_ofFn] using h1
      simp only [List.size_toArray, hsize]
      exact this
    simp only [List.getElem_ofFn]
    change (expand runs).toArray[i]! = _
    rw [getElem!_pos (expand runs).toArray i h1']
    simp

private theorem ranksOf_dense (bytes : Array UInt8) :
    (ranksOf (.dense bytes)).toList = List.ofFn fun i : Fin registerCount => denseField bytes i.val := by
  simp only [ranksOf, denseField, Vector.toList_ofFn]

/-- The validated register vector, by encoding. -/
private theorem registerRanks_spec (bytes : Bytes) :
    registerRanks bytes =
      if validHeader bytes then
        if bytes[4]? == some 0 then
          some (List.ofFn fun i : Fin registerCount => denseField (bytes.drop 16).toArray i.val)
        else (decodeSparse registerCount [] (bytes.drop 16)).map expand
      else none := by
  unfold registerRanks readRegisters
  by_cases hv : validHeader bytes = true
  · simp only [hv, ite_true]
    by_cases hd : (bytes[4]? == some 0) = true
    · simp [hd, ranksOf_dense, headerBytes]
    · simp only [hd]
      cases hs : decodeSparse registerCount [] (bytes.drop headerBytes) with
      | some runs =>
        have := (decodeSparse_spec hs).1
        simp [headerBytes] at hs
        simp [hs, ranksOf_sparse runs this]
      | none =>
        simp [headerBytes] at hs
        simp only [headerBytes, hs]
        split
        · rename_i heq
          revert heq
          simp only [Bool.false_eq_true, ite_false]
          by_cases hs2 : (scanSparse true registerCount [] (List.drop 16 bytes)).isSome = true
          · simp [hs2, ExceptT.run, ExceptT.mk]
          · simp [hs2, ExceptT.run, throw, throwThe, MonadExceptOf.throw, ExceptT.mk]
        · simp
  · simp [hv]

/-! ## Public facts -/

theorem redisHisto_eq (bytes : Bytes) : redisHisto bytes = (registerRanks bytes).map histogram := by
  rw [registerRanks_spec]
  unfold redisHisto
  by_cases hv : validHeader bytes = true
  · by_cases hd : (bytes[4]? == some 0) = true
    · simp [hv, hd, accumulate_zero]
    · simp only [hv, hd, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      cases decodeSparse registerCount [] (bytes.drop 16) <;> simp [sparseRunHisto_zero]
  · simp [hv]

theorem registerRanks_dense {bytes : Bytes} (valid : validHeader bytes = true)
    (dense : bytes[4]? = some 0) :
    registerRanks bytes =
      some (List.ofFn fun i : Fin 16384 => denseField (bytes.drop 16).toArray i.val) := by
  rw [registerRanks_spec]
  simp only [valid, dense, beq_self_eq_true, ite_true]
  rfl

private theorem denseField_lt (payload : Array UInt8) (i : Nat) : denseField payload i < 64 := by
  unfold denseField
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem registerRanks_facts {bytes : Bytes} {ranks : List Nat}
    (h : registerRanks bytes = some ranks) :
    ranks.length = 16384 ∧ (∀ x ∈ ranks, x < 64) ∧ (bytes[4]? ≠ some 0 → ∀ x ∈ ranks, x ≤ 32) := by
  rw [registerRanks_spec] at h
  by_cases hv : validHeader bytes = true
  · by_cases hd : (bytes[4]? == some 0) = true
    · simp only [hv, hd, ite_true, Option.some.injEq] at h
      subst h
      refine ⟨by rw [List.length_ofFn]; rfl, ?_, fun hn => absurd (by simpa using hd) hn⟩
      intro x hx
      simp only [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact denseField_lt _ _
    · simp only [hv, hd, Bool.false_eq_true, ite_true, ite_false] at h
      cases hs : decodeSparse registerCount [] (bytes.drop 16) with
      | none => simp [hs] at h
      | some runs =>
        simp only [hs, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hl, hr⟩ := decodeSparse_spec hs
        have hle : ∀ x ∈ expand runs, x ≤ 32 := by
          intro x hx
          simp only [expand, List.mem_flatMap, List.mem_replicate] at hx
          obtain ⟨run, hrun, _, rfl⟩ := hx
          exact hr run hrun
        exact ⟨by rw [expand_length, hl], fun x hx => by have := hle x hx; omega, fun _ => hle⟩
  · simp [hv] at h

theorem registerUpdate_bounds (element : Bytes) :
    (registerUpdate element).1 < 16384 ∧
      1 ≤ (registerUpdate element).2 ∧ (registerUpdate element).2 ≤ hashRankMax := by
  have hrank : ∀ fuel bits, 1 ≤ rankOf fuel bits ∧ rankOf fuel bits ≤ fuel + 1 := by
    intro fuel
    induction fuel with
    | zero => intro bits; simp [rankOf]
    | succ fuel ih =>
      intro bits
      have := ih (bits >>> 1)
      simp only [rankOf]
      split <;> omega
  refine ⟨?_, (hrank 50 _).1, (hrank 50 _).2⟩
  simp only [registerUpdate, UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-! ## Zero sketches -/

private theorem registerRanks_of_readRegisters {bytes : Bytes} {registers : Registers}
    (valid : validHeader bytes = true) (h : (readRegisters bytes).run = some (.ok registers)) :
    registerRanks bytes = some (ranksOf registers).toList := by
  simp [registerRanks, valid, h]

private theorem zeroRanks_mem {ranks : Vector Nat registerCount} (h : zeroRanks ranks = true) :
    ∀ x ∈ ranks.toList, x = 0 := by
  intro x hx
  unfold zeroRanks at h
  rw [Vector.all_eq_true] at h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i (by simpa using hi)
  simpa using this

theorem validatedZero_registers {bytes : Bytes} (zero : validatedZero bytes = true) :
    ∃ ranks, registerRanks bytes = some ranks ∧ ∀ x ∈ ranks, x = 0 := by
  unfold validatedZero at zero
  simp only [Bool.and_eq_true] at zero
  obtain ⟨valid, rest⟩ := zero
  cases hc : (countRegisters bytes).run with
  | none => simp [hc] at rest
  | some result =>
    cases result with
    | error => simp [hc] at rest
    | ok registers =>
      simp only [hc] at rest
      have hread : (readRegisters bytes).run = some (.ok registers) := by
        unfold countRegisters at hc
        split at hc
        · simp [ExceptT.run, ExceptT.mk] at hc
        · exact hc
      exact ⟨_, registerRanks_of_readRegisters valid hread, zeroRanks_mem rest⟩

/-! ## Joined registers -/

private theorem sketch_ranks_none : (sketch none).ranks.toList = List.replicate 16384 0 := by
  show (Vector.replicate registerCount 0).toList = _
  rw [Vector.toList_replicate]
  rfl

private theorem join_toList (a b : Sketch) :
    (a.join b).ranks.toList = join a.ranks.toList b.ranks.toList := by
  simp [Sketch.join, join, Vector.toList_zipWith]

private theorem readKey_contributes {store : Store} {key : Key} {input : Option (Bytes × Registers)}
    (h : (readKey store key).run = some (.ok input)) :
    Contributes store key (sketch input).ranks.toList := by
  cases hg : store.getString key with
  | error reason => simp [readKey, readHeader, hg, ExceptT.run_bind] at h
  | ok value =>
    cases value with
    | none =>
      simp [readKey, readHeader, hg, ExceptT.run_bind] at h
      subst h
      exact Or.inl ⟨hg, sketch_ranks_none⟩
    | some bytes =>
      by_cases hv : validHeader bytes = true
      · cases hr : (readRegisters bytes).run with
        | none => simp [readKey, readHeader, hg, hv, hr, ExceptT.run_bind] at h
        | some result =>
          cases result with
          | error => simp [readKey, readHeader, hg, hv, hr, ExceptT.run_bind, Except.map] at h
          | ok registers =>
            simp [readKey, readHeader, hg, hv, hr, ExceptT.run_bind, Except.map] at h
            subst h
            exact Or.inr ⟨bytes, hg, registerRanks_of_readRegisters hv hr⟩
      · simp [readKey, readHeader, hg, hv, ExceptT.run_bind] at h

private theorem registerRanks_inv {bytes : Bytes} {ranks : List Nat}
    (h : registerRanks bytes = some ranks) :
    validHeader bytes = true ∧ ∃ registers, (readRegisters bytes).run = some (.ok registers) ∧
      (ranksOf registers).toList = ranks := by
  unfold registerRanks at h
  split at h
  · rename_i hv
    split at h
    · rename_i registers hr
      simp only [Option.some.injEq] at h
      exact ⟨hv, registers, hr, h⟩
    · simp at h
  · simp at h

private theorem contributes_readKey {store : Store} {key : Key} {ranks : List Nat}
    (h : Contributes store key ranks) :
    ∃ input, (readKey store key).run = some (.ok input) ∧ (sketch input).ranks.toList = ranks := by
  rcases h with ⟨hg, rfl⟩ | ⟨bytes, hg, hr⟩
  · exact ⟨none, by simp [readKey, readHeader, hg, ExceptT.run_bind], sketch_ranks_none⟩
  · obtain ⟨hv, registers, hread, rfl⟩ := registerRanks_inv hr
    refine ⟨some (bytes, registers), ?_, rfl⟩
    simp [readKey, readHeader, hg, hv, hread, ExceptT.run_bind, Except.map]

private theorem collect_sound (store : Store) (keys : List Key) (acc union : Sketch)
    (h : (collect store acc keys).run = some (.ok union)) :
    ∃ inputs, List.Forall₂ (Contributes store) keys inputs ∧
      union.ranks.toList = inputs.foldl join acc.ranks.toList := by
  induction keys generalizing acc with
  | nil =>
    simp [collect, pure, ExceptT.pure, ExceptT.mk] at h
    change some (Except.ok acc) = some (Except.ok union) at h
    simp only [Option.some.injEq, Except.ok.injEq] at h
    subst h
    exact ⟨[], .nil, rfl⟩
  | cons key rest ih =>
    simp only [collect, ExceptT.run_bind] at h
    cases hr : (readKey store key).run with
    | none => simp [hr] at h
    | some result =>
      cases result with
      | error => simp [hr] at h
      | ok input =>
        simp only [hr] at h
        obtain ⟨inputs, hall, heq⟩ := ih _ h
        refine ⟨(sketch input).ranks.toList :: inputs, .cons (readKey_contributes hr) hall, ?_⟩
        rw [heq, join_toList]
        rfl

private theorem collect_complete (store : Store) (keys : List Key) (inputs : List (List Nat))
    (hall : List.Forall₂ (Contributes store) keys inputs) (acc : Sketch) :
    ∃ union, (collect store acc keys).run = some (.ok union) ∧
      union.ranks.toList = inputs.foldl join acc.ranks.toList := by
  induction hall generalizing acc with
  | nil => exact ⟨acc, rfl, rfl⟩
  | cons hkey _ ih =>
    obtain ⟨input, hr, hranks⟩ := contributes_readKey hkey
    obtain ⟨union, hu, heq⟩ := ih (acc.join (sketch input))
    refine ⟨union, ?_, ?_⟩
    · simp only [collect, ExceptT.run_bind, hr]
      exact hu
    · rw [heq, join_toList, hranks]
      rfl

theorem joinedRanks_iff (store : Store) (keys : List Key) (ranks : List Nat) :
    joinedRanks store keys = some ranks ↔
      ∃ inputs, List.Forall₂ (Contributes store) keys inputs ∧
        ranks = inputs.foldl join (List.replicate 16384 0) := by
  have hempty : Sketch.empty.ranks.toList = List.replicate 16384 0 := sketch_ranks_none
  constructor
  · intro h
    unfold joinedRanks at h
    split at h
    · rename_i union hc
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨inputs, hall, heq⟩ := collect_sound _ _ _ _ hc
      exact ⟨inputs, hall, by rw [heq, hempty]⟩
    · simp at h
  · rintro ⟨inputs, hall, rfl⟩
    obtain ⟨union, hc, heq⟩ := collect_complete store keys inputs hall Sketch.empty
    unfold joinedRanks
    rw [hc]
    simp only [heq, hempty]

/-! ## Derived histogram facts -/

theorem conservation {ranks : List Nat} (length : ranks.length = 16384)
    (bounded : ∀ x ∈ ranks, x < 64) :
    ((List.range 64).map (bucket ranks)).sum = 16384 ∧ (histogram ranks).toList.sum = 16384 := by
  have h := sum_buckets ranks bounded
  rw [length] at h
  exact ⟨h, by rw [histogram_toList, h]⟩

theorem estimator_split (ranks : List Nat) :
    (estimatorBuckets.map (bucket ranks)).sum + excludedRegisters ranks = ranks.length := by
  unfold estimatorBuckets excludedRegisters hashRankMax
  rw [sum_range_bucket, List.length_eq_countP_add_countP (· < 51 + 1)]
  congr 1
  apply List.countP_congr
  intro x _
  by_cases hx : x < 52
  · have : ¬ 51 < x := by omega
    simp [hx, this]
  · have : 51 < x := by omega
    simp [hx, this]

theorem sparse_excluded {bytes : Bytes} {ranks : List Nat} (h : registerRanks bytes = some ranks)
    (sparse : bytes[4]? ≠ some 0) : excludedRegisters ranks = 0 := by
  have hle := (registerRanks_facts h).2.2 sparse
  unfold excludedRegisters hashRankMax
  rw [List.countP_eq_zero]
  intro x hx
  have := hle x hx
  simp only [decide_eq_true_eq]
  omega

theorem validatedZero_histogram {bytes : Bytes} (zero : validatedZero bytes = true) :
    ∃ ranks, registerRanks bytes = some ranks ∧ bucket ranks 0 = 16384 ∧
      ∀ j, j ≠ 0 → bucket ranks j = 0 := by
  obtain ⟨ranks, h, hz⟩ := validatedZero_registers zero
  refine ⟨ranks, h, ?_, ?_⟩
  · rw [(bucket_zero_eq_length ranks).2 hz, (registerRanks_facts h).1]
  · intro j hj
    unfold bucket
    rw [List.countP_eq_zero]
    intro x hx
    rw [hz x hx]
    simp only [beq_iff_eq]
    omega

private theorem contributes_facts {store : Store} {key : Key} {ranks : List Nat}
    (h : Contributes store key ranks) : ranks.length = 16384 ∧ ∀ x ∈ ranks, x < 64 := by
  rcases h with ⟨_, rfl⟩ | ⟨bytes, _, hr⟩
  · exact ⟨List.length_replicate, fun x hx => by rw [(List.mem_replicate.1 hx).2]; decide⟩
  · exact ⟨(registerRanks_facts hr).1, (registerRanks_facts hr).2.1⟩

private theorem join_facts {a b : List Nat} (ha : a.length = 16384 ∧ ∀ x ∈ a, x < 64)
    (hb : b.length = 16384 ∧ ∀ x ∈ b, x < 64) :
    (join a b).length = 16384 ∧ ∀ x ∈ join a b, x < 64 := by
  refine ⟨by simp [join, ha.1, hb.1], ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [join, List.getElem_zipWith]
  have h1 := ha.2 _ (List.getElem_mem (l := a) (n := i) (by simp [join] at hi; omega))
  have h2 := hb.2 _ (List.getElem_mem (l := b) (n := i) (by simp [join] at hi; omega))
  omega

theorem joinedRanks_facts {store : Store} {keys : List Key} {ranks : List Nat}
    (h : joinedRanks store keys = some ranks) :
    ranks.length = 16384 ∧ ∀ x ∈ ranks, x < 64 := by
  obtain ⟨inputs, hall, rfl⟩ := (joinedRanks_iff store keys ranks).1 h
  have key : ∀ (ks : List Key) (is : List (List Nat)), List.Forall₂ (Contributes store) ks is →
      ∀ acc : List Nat, (acc.length = 16384 ∧ ∀ x ∈ acc, x < 64) →
        (is.foldl join acc).length = 16384 ∧ ∀ x ∈ is.foldl join acc, x < 64 := by
    intro ks is hall
    induction hall with
    | nil => intro acc hacc; exact hacc
    | cons hk _ ih => intro acc hacc; exact ih _ (join_facts hacc (contributes_facts hk))
  exact key keys inputs hall _
    ⟨List.length_replicate, fun x hx => by rw [(List.mem_replicate.1 hx).2]; decide⟩

end Silmaril.Proofs.Servers.Redis.Data.HyperLogLog.Histogram
