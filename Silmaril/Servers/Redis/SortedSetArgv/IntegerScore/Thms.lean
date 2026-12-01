module

public import Silmaril.Servers.Redis.SortedSetArgv.IntegerScore.Defs
import Silmaril.Proofs.Servers.Redis.SortedSetArgv.IntegerScore.Exact
import Silmaril.Servers.Redis.ListArgv.Thms

public section

namespace Silmaril.Servers.Redis.SortedSetArgv.IntegerScore

open Data.SortedSets (Score)
open Float.Model (Format UnpackedFloat)

theorem significand_exact (magnitude : Nat) (positive : 0 < magnitude) (bounded : magnitude ≤ 2 ^ 53) :
    let (power, mantissa) := significand magnitude
    power ≤ 53 ∧ 2 ^ 52 ≤ mantissa ∧ mantissa < 2 ^ 53 ∧
      mantissa * 2 ^ power = magnitude * 2 ^ 52 :=
  Proofs.Servers.Redis.SortedSetArgv.IntegerScore.significand_exact magnitude positive bounded

theorem integerBits_unpacks {n : Int} (bounded : InExactRange n) (nonzero : n ≠ 0) :
    let (power, mantissa) := significand n.natAbs
    ∃ positive, UnpackedFloat.unpack Format.binary64 (integerBits n).toBitVec =
      .finite (if n < 0 then .negative else .positive) mantissa ((power : Int) - 52) positive :=
  Proofs.Servers.Redis.SortedSetArgv.IntegerScore.integerBits_unpacks bounded nonzero

theorem integerScore_admitted (n : Int) (bounded : InExactRange n) :
    ∃ score, Score.ofBits? (integerBits n) = some score :=
  Proofs.Servers.Redis.SortedSetArgv.IntegerScore.integerScore_admitted n bounded

theorem score_iff (n : Int) (bounded : InExactRange n) (score : Score) :
    Score.ofBits? (integerBits n) = some score ↔ score.bits = integerBits n :=
  Proofs.Servers.Redis.SortedSetArgv.IntegerScore.integerScore_iff n bounded score

theorem bits_iff (word : Bytes) (bits : UInt64) :
    bits? word = some bits ↔ Parses word bits := by
  simp [bits?, Parses, Option.bind_eq_some_iff, ListArgv.signed_iff, eq_comm (a := bits)]

end Silmaril.Servers.Redis.SortedSetArgv.IntegerScore
