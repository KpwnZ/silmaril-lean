module

public import Silmaril.Servers.Redis.SortedSetArgv.IntegerScore.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.SortedSetArgv.IntegerScore

open Silmaril.Servers.Redis.SortedSetArgv.IntegerScore
open Silmaril.Servers.Redis.Data.SortedSets (Score)
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat

/-- The implicit bit is present and the normalized significand represents the
original magnitude exactly, including the upper endpoint 2^53. -/
theorem significand_exact (magnitude : Nat) (positive : 0 < magnitude) (bounded : magnitude ≤ 2 ^ 53) :
    let (power, mantissa) := significand magnitude
    power ≤ 53 ∧ 2 ^ 52 ≤ mantissa ∧ mantissa < 2 ^ 53 ∧
      mantissa * 2 ^ power = magnitude * 2 ^ 52 := by
  by_cases boundary : magnitude = 2 ^ 53
  · subst magnitude
    decide
  rw [significand, ite_eq_right boundary]
  dsimp only
  have nonzero := Nat.ne_of_gt positive
  have powerLt := (Nat.log2_lt nonzero).mpr (Nat.lt_of_le_of_ne bounded boundary)
  have powerLe : magnitude.log2 ≤ 52 := by omega
  have shifted : magnitude.log2 + (52 - magnitude.log2) = 52 := by omega
  have shifted' : magnitude.log2 + 1 + (52 - magnitude.log2) = 53 := by omega
  rw [Nat.shiftLeft_eq]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · calc
      2 ^ 52 = 2 ^ magnitude.log2 * 2 ^ (52 - magnitude.log2) := by
        rw [← Nat.pow_add, shifted]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.log2_self_le nonzero)
  · rw [← shifted', Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
  · rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (52 - _), shifted]

private theorem unpack_sign (sign : Sign) (exponent : BitVec 11) (mantissa : BitVec 52) :
    unpackSign (packComponents Format.binary64 sign exponent mantissa) = sign.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 := by omega
  subst i
  change ((sign.toBitVec ++ exponent ++ mantissa).extractLsb' 63 1).getLsbD 0 = _
  rw [BitVec.getLsbD_extractLsb']
  change ((sign.toBitVec ++ exponent) ++ mantissa).getLsbD 63 = _
  rw [BitVec.getLsbD_append, ite_eq_right (by decide : ¬ 63 < 52)]
  change (sign.toBitVec ++ exponent).getLsbD 11 = _
  rw [BitVec.getLsbD_append, ite_eq_right (by decide : ¬ 11 < 11)]

private theorem implicit_bit {m : Nat} (lower : 2 ^ 52 ≤ m) (upper : m < 2 ^ 53) :
    (1#1 ++ BitVec.ofNat 52 m).toNat = m := by
  rw [BitVec.toNat_append]
  change (2 ^ 52 ||| m % 2 ^ 52) = m
  have reduced : m % 2 ^ 52 = m - 2 ^ 52 := by
    rw [Nat.mod_eq_sub_mod lower, Nat.mod_eq_of_lt (by omega)]
  rw [reduced, Nat.or_comm, Nat.or_two_pow_eq_add_of_lt (by omega)]
  omega

private theorem exponent_field {power : Nat} (powerLe : power ≤ 53) :
    (BitVec.ofNat 11 (1023 + power)).toNat = 1023 + power := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem integerBits_unpacks {n : Int} (bounded : InExactRange n) (nonzero : n ≠ 0) :
    let (power, mantissa) := significand n.natAbs
    ∃ positive, unpack Format.binary64 (integerBits n).toBitVec =
      .finite (if n < 0 then .negative else .positive) mantissa ((power : Int) - 52) positive := by
  have facts := significand_exact n.natAbs (Int.natAbs_pos.mpr nonzero) bounded
  cases equation : significand n.natAbs with
  | mk power mantissa =>
    rw [equation] at facts
    dsimp only at facts ⊢
    obtain ⟨powerLe, lower, upper, _⟩ := facts
    have field := exponent_field powerLe
    have nonmax : BitVec.ofNat 11 (1023 + power) ≠ -1#11 := by
      intro he
      have := congrArg BitVec.toNat he
      simp [field] at this
      omega
    have nonmin : BitVec.ofNat 11 (1023 + power) ≠ 0#11 := by
      intro he
      have := congrArg BitVec.toNat he
      simp [field] at this
    have signed (sign : Sign) : Sign.ofBitVec sign.toBitVec = sign := by cases sign <;> rfl
    refine ⟨by omega, ?_⟩
    unfold integerBits
    rw [ite_eq_right nonzero, equation]
    simp only [unpack, unpackMantissa_packComponents,
      unpackExponent_packComponents, unpack_sign, signed, nonmax, nonmin,
      ite_false, implicit_bit lower upper, field]
    congr 1
    change ((1023 + power : Nat) : Int) - (1023 + 52) = (power : Int) - 52
    omega

private theorem integerBits_canonical (n : Int) (bounded : InExactRange n) :
    integerBits n ≠ 0x8000000000000000 := by
  intro hn
  by_cases hz : n = 0
  · subst n
    contradiction
  · obtain ⟨_, finite⟩ := integerBits_unpacks bounded hz
    rw [hn] at finite
    cases finite

private theorem integerBits_repack (n : Int) (bounded : InExactRange n) :
    (Float.Model.ofBits (integerBits n)).toBits = integerBits n := by
  by_cases hz : n = 0
  · subst n
    rfl
  have facts := significand_exact n.natAbs (Int.natAbs_pos.mpr hz) bounded
  have fields := integerBits_unpacks bounded hz
  cases field : significand n.natAbs with
  | mk power mantissa =>
    rw [field] at facts fields
    obtain ⟨powerLe, lower, upper, _⟩ := facts
    obtain ⟨_, finite⟩ := fields
    have size : mantissa.log2 = 52 := by
      have nonzero : mantissa ≠ 0 := by omega
      have := (Nat.le_log2 nonzero).mpr lower
      have := (Nat.log2_lt nonzero).mpr upper
      omega
    have bias : (((power : Int) - 52) + Format.binary64.exponentBias +
        Format.binary64.mantissaBitsWithoutImplicit).toNat = 1023 + power := by
      change ((power : Int) - 52 + 1023 + 52).toNat = 1023 + power
      omega
    change UInt64.ofBitVec (pack Format.binary64 (unpack Format.binary64 (integerBits n).toBitVec)) = _
    rw [finite, pack, size, bias]
    have fits : ¬ 2 ^ Format.binary64.exponentBits ≤ 1023 + power + 1 := by
      change ¬ 2 ^ 11 ≤ 1023 + power + 1
      omega
    rw [ite_eq_right fits, ite_eq_left (by decide : (52 : Nat) + 1 = Format.binary64.mantissaBits)]
    simp [integerBits, hz, field]

theorem integerScore_admitted (n : Int) (bounded : InExactRange n) :
    ∃ score, Score.ofBits? (integerBits n) = some score := by
  have nonNaN : (Float.Model.ofBits (integerBits n)).isNaN = false := by
    change (unpack Format.binary64 (Float.Model.ofBits (integerBits n)).toBits.toBitVec).isNaN = false
    rw [integerBits_repack n bounded]
    by_cases hz : n = 0
    · subst n
      rfl
    · obtain ⟨_, finite⟩ := integerBits_unpacks bounded hz
      rw [finite]
      rfl
  simp [Score.ofBits?, integerBits_canonical n bounded, nonNaN]

theorem integerScore_iff (n : Int) (bounded : InExactRange n) (score : Score) :
    Score.ofBits? (integerBits n) = some score ↔ score.bits = integerBits n := by
  constructor
  · intro h
    unfold Score.ofBits? at h
    rw [dite_eq_right (integerBits_canonical n bounded)] at h
    split at h
    · cases h
      rfl
    · contradiction
  · intro h
    simp [← h, Score.ofBits?, score.canonicalZero, score.nonNaN]

end Silmaril.Proofs.Servers.Redis.SortedSetArgv.IntegerScore
