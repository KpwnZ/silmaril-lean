module

import Silmaril.Servers.Redis.Data.Arrays.Scan.Thms

/-! Kernel-checked examples for `ARSCAN key start end [LIMIT count]`. -/

namespace Silmaril.Servers.Redis.Data.Arrays.Scan

private def key : Key := [0, 255]
private def other : Key := [7]
private def top : Nat := 18446744073709551614
private def empty : Store := Store.empty
private def strings : Store := empty.setString key [3]
/-- Holes at 0, 1, 3, 4, 6 and above; empty bytes occupy 5. -/
private def entries : List (Nat × Bytes) := [(2, [0]), (5, []), (7, [120]), (2 ^ 63, [104])]
private def sparse : Store := (empty.write key (some (.array ⟨entries⟩))).setString other [1]
private def edges : Store := empty.write key (some (.array ⟨[(0, [97]), (top, [122])]⟩))
private def pairs (items : List (Nat × Bytes)) : Response := .ok (.array (items.map pairReply))
private def arscan (start stop : Int) (limit : Option Int := none) : Command :=
  .arscan key start stop limit

-- Forward, reversed and singleton ranges, both endpoints included.
example : step sparse (arscan 0 7) = (pairs [(2, [0]), (5, []), (7, [120])], sparse) := rfl
example : step sparse (arscan 7 0) = (pairs [(7, [120]), (5, []), (2, [0])], sparse) := rfl
example : step sparse (arscan 2 7) = (pairs [(2, [0]), (5, []), (7, [120])], sparse) := rfl
example : step sparse (arscan 6 3) = (pairs [(5, [])], sparse) := rfl
example : step sparse (arscan 5 5) = (pairs [(5, [])], sparse) := rfl
example : step sparse (arscan 4 4) = (pairs [], sparse) := rfl
example : step sparse (arscan 8 100) = (pairs [], sparse) := rfl
-- Indices at and above 2^63 are logical integers.
example : step sparse (arscan 0 top) = (pairs entries, sparse) := rfl
example : step sparse (arscan top 6) = (pairs [(2 ^ 63, [104]), (7, [120])], sparse) := rfl

-- Holes give no pair, while ARGETRANGE gives null for them; empty bytes are a value.
example : step sparse (arscan 4 6) = (pairs [(5, [])], sparse) := rfl
example : Arrays.step sparse (.argetrange key 4 6) =
    (.ok (.array [.null, .bulk [], .null]), sparse) := rfl

-- LIMIT keeps a prefix in traversal order, and a large one keeps everything.
example : step sparse (arscan 0 top (some 1)) = (pairs [(2, [0])], sparse) := rfl
example : step sparse (arscan top 0 (some 2)) = (pairs [(2 ^ 63, [104]), (7, [120])], sparse) :=
  rfl
example : step sparse (arscan 0 top (some 4)) = (pairs entries, sparse) := rfl
example : step sparse (arscan 0 top (some 9223372036854775807)) = (pairs entries, sparse) := rfl

-- Endpoint conversion: the largest index, its successor, and the signed underflow fallback.
example : step edges (arscan top 0) = (pairs [(top, [122]), (0, [97])], edges) := rfl
example : step edges (arscan (top + 1) 0) = (.error (.base .invalidIndex), edges) := rfl
example : step edges (arscan 0 (-1)) = (.error (.base .invalidIndex), edges) := rfl
example : step edges (arscan (-9223372036854775808) 0) = (.error (.base .invalidIndex), edges) :=
  rfl
example : step edges (arscan (-9223372036854775809) 0) = (pairs [(0, [97])], edges) := rfl
example : step edges (arscan (-18446744073709551615) 0) = (pairs [(0, [97])], edges) := rfl
example : step edges (arscan (-18446744073709551614) 0) = (pairs [(0, [97])], edges) := rfl
example : step edges (arscan (-18446744073709551616) 0) = (.error (.base .invalidIndex), edges) :=
  rfl
example : step edges (arscan (-9223372036854775810) top) = (pairs [(top, [122])], edges) := rfl

-- LIMIT bounds.
example : checkLimit (some 0) = .error .limitNotPositive := rfl
example : checkLimit (some (-9223372036854775808)) = .error .limitNotPositive := rfl
example : checkLimit (some (-9223372036854775809)) = .error .invalidInteger := rfl
example : checkLimit (some 9223372036854775808) = .error .invalidInteger := rfl
example : checkLimit (some 9223372036854775807) = .ok (some 9223372036854775807) := rfl

-- Order: start, end, LIMIT, then WRONGTYPE, then a missing key.
example : step strings (arscan (-1) (-1) (some 0)) = (.error (.base .invalidIndex), strings) := rfl
example : step empty (arscan 0 (-1) (some 0)) = (.error (.base .invalidIndex), empty) := rfl
example : step strings (arscan 0 0 (some 0)) = (.error .limitNotPositive, strings) := rfl
example : step empty (arscan 0 0 (some 0)) = (.error .limitNotPositive, empty) := rfl
example : step strings (arscan 0 0 (some (2 ^ 63))) = (.error .invalidInteger, strings) := rfl
example : step strings (arscan 0 0) = (.error (.base .wrongType), strings) := rfl
example : step empty (arscan 0 top (some 1)) = (pairs [], empty) := rfl

-- Landed forms are unchanged.
example : step sparse (.base (.arcount key)) = (.ok (.integer 4), sparse) := rfl
example : step sparse (.base (.arget key 5)) = (.ok (.bulk []), sparse) := rfl
example : step strings (.base (.arget key 0)) = (.error (.base .wrongType), strings) := rfl
example : step sparse (.base (.ardel key 5 [])) = ((Arrays.step sparse (.ardel key 5 [])).1.mapError
    .base, (Arrays.step sparse (.ardel key 5 [])).2) := rfl

-- The central header theorems use only the standard axioms.
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Scan.error_preserves_store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms error_preserves_store
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Scan.step_base_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms step_base_error
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Scan.scan_start_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms scan_start_error
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Scan.scan_ok_args' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms scan_ok_args
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Scan.mem_window_iff_readSlot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mem_window_iff_readSlot
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Scan.window_unique_ascending' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms window_unique_ascending
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Scan.window_unique_descending' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms window_unique_descending
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Scan.window_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms window_full
/--
info: 'Silmaril.Servers.Redis.Data.Arrays.Scan.scan_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms scan_limit

end Silmaril.Servers.Redis.Data.Arrays.Scan
