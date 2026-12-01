module

public import Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge.Defs
import all Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge.Defs
import all Silmaril.Servers.Redis.Data.HyperLogLog.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.HyperLogLog.CountMerge

open Silmaril.Servers.Redis (Bytes Key)
open Silmaril.Servers.Redis.Data (Reply Store)
open Silmaril.Servers.Redis.Data.HyperLogLog (validHeader Registers registerCount)
open Silmaril.Servers.Redis.Data.HyperLogLog.CountMerge

private theorem finish_error {store : Store} {key : Key} {result : Checked (Reply × Option Bytes)}
    {reason : Error} {after : Store}
    (h : finish store key result = some (.error reason, after)) : after = store := by
  unfold finish at h
  split at h <;> simp_all

private theorem collect_missing (store : Store) (keys : List Key) (acc : Sketch)
    (missing : ∀ k ∈ keys, store.getString k = .ok none) :
    (collect store acc keys).run = some (.ok acc) := by
  induction keys with
  | nil => rfl
  | cons key rest ih =>
    have hkey := missing key (by simp)
    have hrest : ∀ k ∈ rest, store.getString k = .ok none := fun k hk => missing k (by simp [hk])
    have hread : (readKey store key).run = some (.ok none) := by
      simp [readKey, readHeader, hkey, ExceptT.run_bind]
    have hjoin : acc.join (sketch none) = acc := by
      cases acc with
      | mk dense ranks =>
        have hranks : ranks.zipWith max (Vector.replicate registerCount 0) = ranks := by
          apply Vector.ext
          intro i hi
          simp
        simp [Sketch.join, sketch, Sketch.empty, hranks]
    simp [collect, ExceptT.run_bind, hread, hjoin, ih hrest]

private theorem join_repeat (acc x : Sketch) : (acc.join x).join x = acc.join x := by
  rcases acc with ⟨a, ar⟩
  rcases x with ⟨b, br⟩
  have ranks : (ar.zipWith max br).zipWith max br = ar.zipWith max br := by
    apply Vector.ext
    intro i hi
    simp
  simp [Sketch.join, ranks]

private theorem join_self (x : Sketch) : x.join x = x := by
  cases x
  simp [Sketch.join]

private theorem collect_duplicate (store : Store) (before rest : List Key) (key : Key)
    (acc : Sketch) :
    collect store acc (before ++ key :: key :: rest) = collect store acc (before ++ key :: rest) := by
  induction before generalizing acc with
  | nil =>
    apply ExceptT.ext
    cases h : (readKey store key).run with
    | none => simp [collect, ExceptT.run_bind, h]
    | some result => cases result <;> simp [collect, ExceptT.run_bind, h, join_repeat]
  | cons first before ih =>
    simp only [List.cons_append, collect]
    exact congrArg (fun next : Option (Bytes × Registers) → Checked Sketch => readKey store first >>= next)
      (funext fun input => ih (acc.join (sketch input)))

theorem error_preserves_store (sparseMaxBytes : Nat) (store after : Store)
    (command : Command) (reason : Error)
    (h : step sparseMaxBytes store command = some (.error reason, after)) : after = store := by
  cases command with
  | pfcount key more => cases more <;> exact finish_error h
  | pfmerge destination sources => exact finish_error h

theorem pfcount_missing (sparseMaxBytes : Nat) (store : Store) (key : Key)
    (missing : store.getString key = .ok none) :
    step sparseMaxBytes store (.pfcount key []) = some (.ok (.integer 0), store) := by
  simp [step, finish, countOne, readHeader, missing, ExceptT.run_bind]

theorem pfcount_cache_hit (sparseMaxBytes : Nat) (store : Store) (key : Key)
    {bytes : Bytes} {card : UInt64} (lookup : store.getString key = .ok (some bytes))
    (valid : validHeader bytes = true) (cached : cachedCardinality bytes = some card) :
    step sparseMaxBytes store (.pfcount key []) = some (.ok (.integer (Int.ofNat card.toNat)), store) := by
  have h : (countOne store key).run = some (.ok (.integer (Int.ofNat card.toNat), none)) := by
    simp [countOne, readHeader, lookup, valid, ExceptT.run_bind, cached]
  simp [step, finish, h]

theorem pfcount_zero_cache_fill (sparseMaxBytes : Nat) (store : Store) (key : Key)
    {bytes : Bytes} (lookup : store.getString key = .ok (some bytes))
    (valid : validHeader bytes = true) (uncached : cachedCardinality bytes = none)
    (zero : validatedZero bytes = true) :
    step sparseMaxBytes store (.pfcount key []) =
      some (.ok (.integer 0), store.setString key (writeZeroCache bytes)) := by
  have h : (countOne store key).run = some (.ok (.integer 0, some (writeZeroCache bytes))) := by
    unfold validatedZero at zero
    cases hr : (countRegisters bytes).run with
    | none => simp [hr] at zero
    | some result =>
      cases result with
      | error reason => simp [hr] at zero
      | ok registers =>
        simp [valid, hr] at zero
        simp [countOne, readHeader, lookup, valid, uncached, ExceptT.run_bind, hr, zero]
  simp [step, finish, h]

theorem pfcount_many_result (sparseMaxBytes : Nat) (store after : Store)
    (key next : Key) (more : List Key) (reply : Response)
    (h : step sparseMaxBytes store (.pfcount key (next :: more)) = some (reply, after)) :
    after = store ∧ (reply = .ok (.integer 0) ∨ ∃ reason, reply = .error reason) := by
  change finish store key (countMany store (key :: next :: more)) = _ at h
  unfold finish countMany at h
  simp only [ExceptT.run_bind] at h
  cases hc : (collect store Sketch.empty (key :: next :: more)).run with
  | none => simp [hc] at h
  | some result =>
    cases result with
    | error reason =>
      simp [hc] at h
      exact ⟨h.2.symm, Or.inr ⟨reason, h.1.symm⟩⟩
    | ok union =>
      by_cases hz : zeroRanks union.ranks = true
      · simp [hc, hz] at h
        exact ⟨h.2.symm, Or.inl h.1.symm⟩
      · simp [hc, hz] at h

private theorem zeroRanks_empty : zeroRanks Sketch.empty.ranks = true := by
  unfold zeroRanks Sketch.empty
  rw [Vector.all_replicate]
  split <;> rfl

theorem pfcount_many_missing (sparseMaxBytes : Nat) (store : Store) (key next : Key)
    (more : List Key) (missing : ∀ k ∈ key :: next :: more, store.getString k = .ok none) :
    step sparseMaxBytes store (.pfcount key (next :: more)) = some (.ok (.integer 0), store) := by
  simp [step, finish, countMany, ExceptT.run_bind, collect_missing store _ _ missing, zeroRanks_empty]

theorem pfmerge_writes_destination (sparseMaxBytes : Nat) (store after : Store)
    (destination : Key) (sources : List Key) (reply : Reply)
    (h : step sparseMaxBytes store (.pfmerge destination sources) = some (.ok reply, after)) :
    reply = .ok ∧ ∃ bytes, after = store.setString destination bytes := by
  change finish store destination (merge sparseMaxBytes store destination sources) = _ at h
  unfold finish merge at h
  simp only [ExceptT.run_bind] at h
  cases hi : (readKey store destination).run with
  | none => simp [hi] at h
  | some result =>
    cases result with
    | error reason => simp [hi] at h
    | ok input =>
      cases hu : (collect store (sketch input) sources).run with
      | none => simp [hi, hu] at h
      | some checked =>
        cases checked with
        | error reason => simp [hi, hu] at h
        | ok union =>
          cases hw : writeMerge sparseMaxBytes input union with
          | none => simp [hi, hu, hw] at h
          | some bytes =>
            simp [hi, hu, hw] at h
            exact ⟨h.1.symm, bytes, h.2.symm⟩

theorem pfmerge_all_missing (sparseMaxBytes : Nat) (store : Store)
    (destination : Key) (sources : List Key)
    (missing : ∀ k ∈ destination :: sources, store.getString k = .ok none) :
    step sparseMaxBytes store (.pfmerge destination sources) = some (.ok .ok,
      store.setString destination ([72, 89, 76, 76, 1] ++ List.replicate 10 0 ++ [128, 127, 255])) := by
  have hd := missing destination (by simp)
  have hr : (readKey store destination).run = some (.ok none) := by
    simp [readKey, readHeader, hd, ExceptT.run_bind]
  have hs : (collect store (sketch none) sources).run = some (.ok (sketch none)) :=
    collect_missing store sources _ (fun key hk => missing key (by simp [hk]))
  have hbytes : writeMerge sparseMaxBytes none (sketch none) =
      some ([72, 89, 76, 76, 1] ++ List.replicate 10 0 ++ [128, 127, 255]) := by
    have h := zeroRanks_empty
    simp only [writeMerge, sketch, h, show Sketch.empty.dense = false from rfl, Bool.false_eq_true,
      ite_false, ite_true]
    rfl
  simp [step, finish, merge, ExceptT.run_bind, hr, hs, hbytes]
  rfl

theorem pfmerge_duplicate_source (sparseMaxBytes : Nat) (store : Store)
    (destination key : Key) (before rest : List Key) :
    step sparseMaxBytes store (.pfmerge destination (before ++ key :: key :: rest)) =
      step sparseMaxBytes store (.pfmerge destination (before ++ key :: rest)) := by
  simp [step, merge, collect_duplicate]

theorem pfmerge_destination_alias (sparseMaxBytes : Nat) (store : Store)
    (destination : Key) (sources : List Key) :
    step sparseMaxBytes store (.pfmerge destination (destination :: sources)) =
      step sparseMaxBytes store (.pfmerge destination sources) := by
  simp only [step, finish, merge, ExceptT.run_bind]
  cases hi : (readKey store destination).run with
  | none => simp
  | some result => cases result <;> simp [collect, hi, ExceptT.run_bind, join_self]

end Silmaril.Proofs.Servers.Redis.Data.HyperLogLog.CountMerge
