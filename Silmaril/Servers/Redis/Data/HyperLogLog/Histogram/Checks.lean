module

import Silmaril.Servers.Redis.Data.HyperLogLog.Histogram.Thms
meta import Silmaril.Servers.Redis.Data.Defs
meta import Silmaril.Servers.Redis.Data.HyperLogLog.Histogram.Defs

namespace Silmaril.Servers.Redis.Data.HyperLogLog.Histogram

private def header (encoding : UInt8) : Bytes :=
  [72, 89, 76, 76, encoding, 0, 0, 0] ++ List.replicate 7 0 ++ [128]

private def dense (prefix_ : Bytes) (suffix : Bytes := []) : Bytes :=
  header 0 ++ prefix_ ++ List.replicate (12288 - prefix_.length - suffix.length) 0 ++ suffix

private def sparse (payload : Bytes) : Bytes := header 1 ++ payload

/-- Histogram with `count` registers at `rank` and the rest at zero. -/
private def single (rank count : Nat) : Histo :=
  Vector.ofFn fun j => (if j.val = rank then count else 0) + (if j.val = 0 then 16384 - count else 0)

private def total (h : Histo) : Nat := h.toList.sum

private def estimatorMass (h : Histo) : Nat := (estimatorBuckets.map fun j => h[j]!).sum

-- Dense ranks the hash never produces are preserved, counted, and excluded from the estimator.
private def dense63 : Bytes := dense (List.replicate 12288 255)
#guard redisHisto dense63 == some (single 63 16384)
#guard (registerRanks dense63).map excludedRegisters == some 16384
#guard (redisHisto dense63).map estimatorMass == some 0

private def dense52 : Bytes := dense [52]
#guard (registerRanks dense52).map (·.take 2) == some [52, 0]
#guard redisHisto dense52 == some (single 52 1)
#guard (registerRanks dense52).map excludedRegisters == some 1
#guard (redisHisto dense52).map estimatorMass == some 16383

-- Rank 51 is the largest hash rank and stays in the estimator domain.
#guard (registerRanks (dense [51])).map excludedRegisters == some 0

-- Register 1 spans bytes 0 and 1, and register 16383 is the top six bits of byte 12287.
#guard (registerRanks (dense [0xc0, 0x0f])).map (·.take 3) == some [0, 63, 0]
#guard (registerRanks (dense [] [0xfc])).map (·.drop 16382) == some [0, 63]
#guard redisHisto (dense [] [0xfc]) == some (single 63 1)

-- The largest sparse rank, 32, in a four-register VAL run, then XZERO for 16380 registers.
private def sparse32 : Bytes := sparse [0xff, 0x7f, 0xfb]
#guard redisHisto sparse32 == some (single 32 4)
#guard (registerRanks sparse32).map excludedRegisters == some 0

-- The same vector in both encodings: rank 5 at register 0.
private def sparse5 : Bytes := sparse [0x90, 0x7f, 0xfe]
private def dense5 : Bytes := dense [5]
#guard registerRanks sparse5 == registerRanks dense5
#guard redisHisto sparse5 == redisHisto dense5
#guard redisHisto sparse5 == some (single 5 1)

-- The empty sparse string: one XZERO of 16384.
#guard redisHisto (sparse [0x7f, 0xff]) == some (single 0 0)

-- Excluded inputs: an XZERO accepted only through the SDS terminator, overflow,
-- short coverage, a wrong dense length and a bad magic.
#guard redisHisto (sparse [0x3f, 0x3f, 0x3f, 0x3e, 0x7f]) == none
#guard redisHisto (sparse [0x7f, 0xff, 0x00]) == none
#guard redisHisto (sparse [0x7f, 0xfe]) == none
#guard redisHisto (header 0 ++ List.replicate 12287 0) == none
#guard redisHisto ([0] ++ (sparse [0x7f, 0xff]).drop 1) == none

-- Joins: missing keys contribute zero; present keys join by maximum, in order.
private def a : Key := [97]
private def b : Key := [98]
private def c : Key := [99]
private def joined : Store :=
  ((Store.empty.setString a dense52).setString b sparse5).setString c (dense [0xc0, 0x0f])
#guard (joinedRanks joined [a, b, c]).map (·.take 3) == some [52, 63, 0]
#guard (joinedRanks joined [a, b, c]).map histogram ==
  some (Vector.ofFn fun j => if j.val = 0 then 16382 else if j.val = 52 ∨ j.val = 63 then 1 else 0)
#guard (joinedRanks joined [b, a]).map (·.take 1) == some [52]
#guard (joinedRanks joined [b, b]) == registerRanks sparse5
#guard (joinedRanks joined [[100]]).map histogram == some (single 0 0)
#guard ((joinedRanks joined [a, c]).map histogram).map total == some 16384
#guard joinedRanks (joined.setString c (sparse [0x7f, 0xfe])) [a, c] == none

-- Hash-produced updates stay inside the estimator domain.
#guard [[], [97], [102, 111, 111], List.replicate 9 7].all fun e =>
  (registerUpdate e).1 < 16384 && 1 ≤ (registerUpdate e).2 && (registerUpdate e).2 ≤ hashRankMax

end Silmaril.Servers.Redis.Data.HyperLogLog.Histogram
