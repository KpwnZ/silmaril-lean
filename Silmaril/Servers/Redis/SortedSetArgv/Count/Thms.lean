module

public import Silmaril.Servers.Redis.SortedSetArgv.Count.Defs
import Silmaril.Proofs.Servers.Redis.SortedSetArgv.Count.Exact
import Silmaril.Proofs.Servers.Redis.SortedSetArgv.Count.Decoder

public section

namespace Silmaril.Servers.Redis.SortedSetArgv.Count

open Data.SortedSets (Score ScoreBound)
open Float.Model (Format UnpackedFloat)

theorem significand_exact (magnitude : Nat) (positive : 0 < magnitude) (bounded : magnitude ≤ 2 ^ 53) :
    let (power, mantissa) := significand magnitude
    power ≤ 53 ∧ 2 ^ 52 ≤ mantissa ∧ mantissa < 2 ^ 53 ∧
      mantissa * 2 ^ power = magnitude * 2 ^ 52 :=
  Proofs.Servers.Redis.SortedSetArgv.Count.significand_exact magnitude positive bounded

theorem integerBits_unpacks {n : Int} (bounded : InExactRange n) (nonzero : n ≠ 0) :
    let (power, mantissa) := significand n.natAbs
    ∃ positive, UnpackedFloat.unpack Format.binary64 (integerBits n).toBitVec =
      .finite (if n < 0 then .negative else .positive) mantissa ((power : Int) - 52) positive :=
  Proofs.Servers.Redis.SortedSetArgv.Count.integerBits_unpacks bounded nonzero

theorem integerScore_admitted (n : Int) (bounded : InExactRange n) :
    ∃ score, Score.ofBits? (integerBits n) = some score :=
  Proofs.Servers.Redis.SortedSetArgv.Count.integerScore_admitted n bounded

theorem score_iff (word : Bytes) (score : Score) :
    score? word = some score ↔ Grammar.Value word score :=
  Proofs.Servers.Redis.SortedSetArgv.Count.score_iff word score

theorem bound_iff (word : Bytes) (bound : ScoreBound) :
    bound? word = some bound ↔ Grammar.Bound word bound :=
  Proofs.Servers.Redis.SortedSetArgv.Count.bound_iff word bound

theorem decode_iff (argv : List Bytes) (request : Data.SortedSets.Command) :
    decode argv = some (.ok request) ↔ Parses argv request :=
  Proofs.Servers.Redis.SortedSetArgv.Count.decode_iff argv request

end Silmaril.Servers.Redis.SortedSetArgv.Count
