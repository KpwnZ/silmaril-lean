module

public import Silmaril.Servers.Redis.WireHistory.SortedAdd.Defs
import Silmaril.Servers.Redis.SortedSetArgv.Add.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.SortedCount.Thms
import Silmaril.Servers.Redis.Wire.Thms
import Silmaril.Servers.Redis.WireHistory.SortedScores.Thms
import Silmaril.Servers.Redis.Data.SortedSets.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.SortedAdd

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.SortedAdd

private theorem base_rejects {word : Bytes} (token : foldName word = SortedSetArgv.Add.token)
    (args : List Bytes) (request : Request) :
    WireHistory.SortedCount.decode (word :: args) ≠ .ok request := by
  simp [WireHistory.SortedCount.decode, SortedSetArgv.Count.decode,
    WireHistory.SortedScores.decode, SortedSetArgv.Scores.decode,
    WireHistory.Lcs.decode, LcsArgv.decode, WireHistory.HyperLogLog.decode, HllArgv.decode,
    WireHistory.PackedBitfields.decode, PackedBitfieldArgv.decode, WireHistory.Arrays.decode, ArrayArgv.decode,
    WireHistory.Streams.decode, StreamArgv.decode, WireHistory.SortedSets.decode, SortedSetArgv.decode,
    WireHistory.Bitmaps.Extended.decode, BitmapArgv.Extended.decode,
    WireHistory.Bitmaps.decode, BitmapArgv.decode, WireHistory.Keyspace.decode, KeyspaceArgv.decode,
    WireHistory.Foundation.decode, FoundationArgv.decode, WireHistory.Strings.decode, StringArgv.decode,
    WireHistory.decode, WireHistory.routeWith, token, Except.map, Except.mapError,
    show SortedSetArgv.Add.token ≠ SortedSetArgv.Count.token from by decide,
    show SortedSetArgv.Add.token ≠ LcsArgv.token from by decide,
    show SortedSetArgv.Add.token ≠ HllArgv.token from by decide,
    show SortedSetArgv.Scores.name? SortedSetArgv.Add.token = none from rfl,
    show PackedBitfieldArgv.name? SortedSetArgv.Add.token = none from rfl,
    show ArrayArgv.name? SortedSetArgv.Add.token = none from rfl,
    show StreamArgv.name? SortedSetArgv.Add.token = none from rfl,
    show SortedSetArgv.name? SortedSetArgv.Add.token = none from rfl,
    show BitmapArgv.Extended.name? SortedSetArgv.Add.token = none from rfl,
    show BitmapArgv.name? SortedSetArgv.Add.token = none from rfl,
    show KeyspaceArgv.name? SortedSetArgv.Add.token = none from rfl,
    show FoundationArgv.select SortedSetArgv.Add.token args = none from rfl,
    show StringArgv.Internal.name? SortedSetArgv.Add.token = none from rfl,
    show WireHistory.dispatch? SortedSetArgv.Add.token = none from rfl]

theorem inherited_unselected {argv : List Bytes} {request : Request}
    (h : WireHistory.SortedCount.Parses argv request) : SortedSetArgv.Add.decode argv = none := by
  cases argv with
  | nil => rfl
  | cons word args =>
    by_cases matched : foldName word = SortedSetArgv.Add.token
    · exact (base_rejects matched args request ((WireHistory.SortedCount.decode_iff ..).mpr h)).elim
    · simp [SortedSetArgv.Add.decode, matched]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.SortedCount.decode_iff ..).mp inherited)
    · exact .add ((SortedSetArgv.Add.decode_iff ..).mp selected)
  · rintro (⟨parsed⟩ | ⟨parsed⟩)
    · exact .inl ⟨inherited_unselected parsed, _, (WireHistory.SortedCount.decode_iff ..).mpr parsed, rfl⟩
    · exact .inr ⟨_, (SortedSetArgv.Add.decode_iff ..).mpr parsed, rfl⟩

theorem decodeFrame_iff (config : Data.Lcs.Config) (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame config bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.FrameAt config.val.maxBulkLen frame argv ∧ bytes = frame ++ rest ∧ decode argv = result := by
  constructor
  · cases read : Wire.readFrameAt config.val.maxBulkLen bytes with
    | error reason => simp [WireHistory.decodeFrameWithAt, read]
    | ok pair =>
      obtain ⟨argv, suffix⟩ := pair
      intro decoded
      simp [WireHistory.decodeFrameWithAt, read] at decoded
      obtain ⟨parsed, rfl⟩ := decoded
      obtain ⟨frame, framed, joined⟩ := (Wire.readFrameAt_iff ..).mp read
      exact ⟨frame, argv, framed, joined, parsed⟩
  · rintro ⟨frame, argv, framed, joined, parsed⟩
    have read := (Wire.readFrameAt_iff config.val.maxBulkLen bytes argv rest).mpr ⟨frame, framed, joined⟩
    simp [WireHistory.decodeFrameWithAt, read, parsed]

theorem zadd_step_iff (config : Data.Lcs.Config) (sparseMaxBytes : Nat)
    (store next : Data.Store) (key : Key) (options : Data.SortedSets.AddOptions)
    (first : UInt64 × Bytes) (more : List (UInt64 × Bytes)) (result : Response) :
    observedStep config sparseMaxBytes store (ofSortedSet (.zadd key options first more)) result next ↔
      let (typed, after) := Data.SortedSets.step store (.zadd key options first more)
      result = response typed ∧ next = after := by
  change WireHistory.SortedScores.observedStep config sparseMaxBytes store
    (WireHistory.SortedScores.ofSortedSet (.zadd key options first more)) result next ↔ _
  rw [WireHistory.SortedScores.sortedSet_step_iff]
  simp only [Data.SortedSets.atomic_iff]
  cases Data.SortedSets.step store (.zadd key options first more) with
  | mk typed after =>
    constructor
    · rintro ⟨_, ⟨⟩, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, rfl, rfl⟩

end Silmaril.Proofs.Servers.Redis.WireHistory.SortedAdd
