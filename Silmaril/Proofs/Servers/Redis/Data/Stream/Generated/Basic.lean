module

public import Silmaril.Servers.Redis.Data.Stream.Generated.Defs
import Silmaril.Servers.Redis.Data.Stream.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.Generated

open Silmaril.Servers.Redis (Key Bytes)
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.Stream
open Silmaril.Servers.Redis.Data.Stream.Generated

attribute [local instance] lexOrd

theorem compare_lt_iff (a b : ID) :
    compare a b = .lt ↔ a.ms < b.ms ∨ a.ms = b.ms ∧ a.seq < b.seq := by
  obtain ⟨am, as⟩ := a; obtain ⟨bm, bs⟩ := b
  show (compareOn ID.components _ _) = _ ↔ _
  simp only [compareOn, ID.components]
  show (compare am bm).then (compare as bs) = .lt ↔ _
  rw [Ordering.then_eq_lt, Std.compare_eq_lt, Std.compare_eq_eq, Std.compare_eq_lt, beq_iff_eq]

private theorem maxComponent_toNat : ID.maxComponent.toNat = 2 ^ 64 - 1 := rfl

private theorem lt_succ_of_lt_max {x : UInt64} (h : x ≠ ID.maxComponent) : x < x + 1 := by
  have hx : x.toNat < 2 ^ 64 - 1 := by
    have hle := UInt64.toNat_lt x
    have hne : x.toNat ≠ 2 ^ 64 - 1 := fun he =>
      h (UInt64.toNat_inj.mp (by rw [maxComponent_toNat, he]))
    omega
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

theorem succ_advance {last : ID} (h : last ≠ ID.max) : compare last (ID.succ last) = .lt := by
  rw [compare_lt_iff]
  unfold ID.succ
  split
  · rename_i hs
    have hm : last.ms ≠ ID.maxComponent := by
      intro hm; exact h (by cases last; simp_all [ID.max])
    exact .inl (lt_succ_of_lt_max hm)
  · rename_i hs
    exact .inr ⟨rfl, lt_succ_of_lt_max hs⟩

theorem auto_advance (now : UInt64) {last : ID} (h : last ≠ ID.max) :
    ∃ id, candidate now last .auto = some id ∧ compare last id = .lt := by
  refine ⟨_, rfl, ?_⟩
  split
  · rename_i hlt; exact (compare_lt_iff _ _).mpr (.inl hlt)
  · exact succ_advance h

theorem nonzero_of_advance {last id : ID} (h : compare last id = .lt) :
    compare ID.min id = .lt := by
  rw [compare_lt_iff] at h ⊢
  simp only [ID.min, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_zero] at h ⊢
  omega

theorem milliseconds_advance (now ms : UInt64) (last : ID) :
    (∃ id, candidate now last (.milliseconds ms) = some id ∧ compare last id = .lt) ↔
      last.ms < ms ∨ last.ms = ms ∧ last.seq ≠ ID.maxComponent := by
  simp only [candidate]
  by_cases hm : last.ms = ms
  · by_cases hs : last.seq = ID.maxComponent
    · simp [hm, hs]
    · simp only [hm, hs, ite_true, ite_false, Option.some.injEq, exists_eq_left', compare_lt_iff,
        true_and, ne_eq, not_false_eq_true, and_true, or_true, iff_true]
      exact .inr (lt_succ_of_lt_max hs)
  · simp only [hm, ite_false, Option.some.injEq, exists_eq_left', compare_lt_iff, false_and,
      or_false, ne_eq]

theorem min_advance (now : UInt64) (spec : IDSpec) :
    ∃ id, candidate now ID.min spec = some id ∧ compare ID.min id = .lt := by
  cases spec with
  | auto => exact auto_advance now (by decide)
  | milliseconds ms =>
    rw [milliseconds_advance]
    by_cases h : ID.min.ms = ms
    · exact .inr ⟨h, by decide⟩
    · left
      simp only [ID.min, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, UInt64.toNat_zero] at h ⊢
      omega

private theorem ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

private theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

theorem execute_xadd_explicit {now : UInt64} {store : Store} {key : Key} {spec : IDSpec}
    {fieldValue : Bytes × Bytes} {more : List (Bytes × Bytes)} {noMkstream : Bool} {id : ID}
    (derived : candidate now (lastGenerated store key) spec = some id) (nonzero : id ≠ ID.min) :
    Generated.execute now store (.xadd key spec fieldValue more noMkstream) =
      Stream.execute store (.xadd key ⟨id, fieldValue, more⟩ noMkstream) := by
  have hz : (id = ID.min) = False := propext ⟨nonzero, False.elim⟩
  simp only [lastGenerated] at derived
  simp only [Generated.execute, Stream.execute, getStream, hz, ite_false]
  split at derived
  · rename_i value h
    simp [h, derived, ok_bind]
  · rename_i h
    cases hk : store key with
    | none => simp [Value.empty, derived, ok_bind]
    | some value => cases value <;> simp_all [error_bind]

private theorem write_valid {store : Store} {key : Key} {value : Stream.Value}
    (valid : StreamsValid store) (hv : value.Valid) :
    StreamsValid (store.write key (some (.stream value))) := by
  intro k v hk
  simp only [Store.write] at hk
  split at hk
  · cases hk; exact hv
  · exact valid k v hk

private theorem lt_of_not_isGE {o : Ordering} (h : ¬(!o.isLT) = true) : o = .lt := by
  cases o <;> simp_all [Ordering.isLT]

theorem step_xadd_valid {now : UInt64} {store next : Store} {key : Key} {spec : IDSpec}
    {fieldValue : Bytes × Bytes} {more : List (Bytes × Bytes)} {noMkstream : Bool}
    {response : Response} (valid : StreamsValid store)
    (h : Generated.step now store (.xadd key spec fieldValue more noMkstream) = (response, next)) :
    StreamsValid next := by
  unfold Generated.step at h
  split at h
  · rename_i reply next' hx
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    simp only [Generated.execute, getStream] at hx
    cases hs : store key with
    | none =>
      simp only [hs, ok_bind] at hx
      split at hx
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj hx); exact valid
      · repeat' split at hx
        all_goals try (cases hx; done)
        cases hx
        have advance := lt_of_not_isGE ‹¬(!(compare _ _).isLT) = true›
        refine write_valid valid (Stream.Value.valid_append Stream.Value.valid_empty ?_ ?_)
        exacts [nonzero_of_advance advance, advance]
    | some value =>
      cases value <;> simp only [hs, ok_bind, error_bind, reduceCtorEq] at hx
      repeat' split at hx
      all_goals try (cases hx; done)
      all_goals cases hx
      · exact valid
      · have advance := lt_of_not_isGE ‹¬(!(compare _ _).isLT) = true›
        simp only [Option.getD_some] at advance ⊢
        refine write_valid valid (Stream.Value.valid_append (valid key _ hs) ?_ ?_)
        exacts [nonzero_of_advance advance, advance]
  · obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact valid

theorem step_xadd_missing (now : UInt64) {store : Store} {key : Key} (spec : IDSpec)
    (fieldValue : Bytes × Bytes) (more : List (Bytes × Bytes)) (missing : store key = none) :
    ∃ id, candidate now ID.min spec = some id ∧ compare ID.min id = .lt ∧
      Generated.step now store (.xadd key spec fieldValue more) =
        (.ok id.reply, store.write key (some (.stream ⟨[⟨id, fieldValue, more⟩], id⟩))) := by
  obtain ⟨id, derived, advance⟩ := min_advance now spec
  refine ⟨id, derived, advance, ?_⟩
  have fresh : (ID.min = ID.max) = False := propext ⟨by decide, False.elim⟩
  simp [Generated.step, Generated.execute, getStream, missing, ok_bind, Value.empty, fresh,
    derived, advance, Value.append]
  rfl

theorem step_xadd_auto (now : UInt64) {store : Store} {key : Key} {value : Stream.Value}
    (fieldValue : Bytes × Bytes) (more : List (Bytes × Bytes)) (noMkstream : Bool)
    (stored : store key = some (.stream value)) (open_ : value.lastGenerated ≠ ID.max) :
    ∃ id, candidate now value.lastGenerated .auto = some id ∧
      compare value.lastGenerated id = .lt ∧
      Generated.step now store (.xadd key .auto fieldValue more noMkstream) =
        (.ok id.reply, store.write key (some (.stream (value.append ⟨id, fieldValue, more⟩)))) := by
  obtain ⟨id, derived, advance⟩ := auto_advance now open_
  refine ⟨id, derived, advance, ?_⟩
  simp only [Generated.step, Generated.execute, getStream, stored, ok_bind]
  simp [open_, derived, advance]
  rfl

theorem error_preserves_store {now : UInt64} {store next : Store} {command : Generated.Command}
    {reason : Error} (h : Generated.step now store command = (.error reason, next)) :
    next = store := by
  unfold Generated.step at h
  split at h
  · cases h
  · exact (Prod.mk.inj h).2.symm

end Silmaril.Proofs.Servers.Redis.Data.Stream.Generated
