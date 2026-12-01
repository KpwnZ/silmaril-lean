module

public import Silmaril.Servers.Redis.SortedSetArgv.Count.Defs
import Silmaril.Servers.Redis.SortedSetArgv.IntegerScore.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.SortedSetArgv.Count

open Silmaril.Servers.Redis.SortedSetArgv
open Silmaril.Servers.Redis.SortedSetArgv.Count
open Silmaril.Servers.Redis.Data.SortedSets (Score)
open Float.Model (Format UnpackedFloat)

theorem significand_exact (magnitude : Nat) (positive : 0 < magnitude) (bounded : magnitude ≤ 2 ^ 53) :
    let (power, mantissa) := significand magnitude
    power ≤ 53 ∧ 2 ^ 52 ≤ mantissa ∧ mantissa < 2 ^ 53 ∧
      mantissa * 2 ^ power = magnitude * 2 ^ 52 :=
  IntegerScore.significand_exact magnitude positive bounded

theorem integerBits_unpacks {n : Int} (bounded : InExactRange n) (nonzero : n ≠ 0) :
    let (power, mantissa) := significand n.natAbs
    ∃ positive, UnpackedFloat.unpack Format.binary64 (integerBits n).toBitVec =
      .finite (if n < 0 then .negative else .positive) mantissa ((power : Int) - 52) positive :=
  IntegerScore.integerBits_unpacks bounded nonzero

theorem integerScore_admitted (n : Int) (bounded : InExactRange n) :
    ∃ score, Score.ofBits? (integerBits n) = some score :=
  IntegerScore.integerScore_admitted n bounded

theorem integerScore_iff (n : Int) (bounded : InExactRange n) (score : Score) :
    Score.ofBits? (integerBits n) = some score ↔ score.bits = integerBits n :=
  IntegerScore.score_iff n bounded score

end Silmaril.Proofs.Servers.Redis.SortedSetArgv.Count
