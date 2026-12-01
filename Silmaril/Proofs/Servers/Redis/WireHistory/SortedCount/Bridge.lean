module

public import Silmaril.Servers.Redis.WireHistory.SortedCount.Defs
import Silmaril.Servers.Redis.SortedSetArgv.Count.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.SortedScores.Thms
import Silmaril.Servers.Redis.Wire.Thms
import Silmaril.Servers.Redis.Data.SortedSets.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.SortedCount

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.SortedCount

private theorem base_rejects {word : Bytes} (token : foldName word = SortedSetArgv.Count.token)
    (args : List Bytes) (request : Request) :
    WireHistory.SortedScores.decode (word :: args) ≠ .ok request := by
  simp [WireHistory.SortedScores.decode, SortedSetArgv.Scores.decode,
    WireHistory.Lcs.decode, LcsArgv.decode, WireHistory.HyperLogLog.decode, HllArgv.decode,
    WireHistory.PackedBitfields.decode, PackedBitfieldArgv.decode, WireHistory.Arrays.decode, ArrayArgv.decode,
    WireHistory.Streams.decode, StreamArgv.decode, WireHistory.SortedSets.decode, SortedSetArgv.decode,
    WireHistory.Bitmaps.Extended.decode, BitmapArgv.Extended.decode,
    WireHistory.Bitmaps.decode, BitmapArgv.decode, WireHistory.Keyspace.decode, KeyspaceArgv.decode,
    WireHistory.Foundation.decode, FoundationArgv.decode, WireHistory.Strings.decode, StringArgv.decode,
    WireHistory.decode, WireHistory.routeWith, token, Except.map, Except.mapError,
    show SortedSetArgv.Count.token ≠ LcsArgv.token from by decide,
    show SortedSetArgv.Count.token ≠ HllArgv.token from by decide,
    show SortedSetArgv.Scores.name? SortedSetArgv.Count.token = none from rfl,
    show PackedBitfieldArgv.name? SortedSetArgv.Count.token = none from rfl,
    show ArrayArgv.name? SortedSetArgv.Count.token = none from rfl,
    show StreamArgv.name? SortedSetArgv.Count.token = none from rfl,
    show SortedSetArgv.name? SortedSetArgv.Count.token = none from rfl,
    show BitmapArgv.Extended.name? SortedSetArgv.Count.token = none from rfl,
    show BitmapArgv.name? SortedSetArgv.Count.token = none from rfl,
    show KeyspaceArgv.name? SortedSetArgv.Count.token = none from rfl,
    show FoundationArgv.select SortedSetArgv.Count.token args = none from rfl,
    show StringArgv.Internal.name? SortedSetArgv.Count.token = none from rfl,
    show WireHistory.dispatch? SortedSetArgv.Count.token = none from rfl]

theorem inherited_unselected {argv : List Bytes} {request : Request}
    (h : WireHistory.SortedScores.Parses argv request) : SortedSetArgv.Count.decode argv = none := by
  cases argv with
  | nil => rfl
  | cons word args =>
    by_cases matched : foldName word = SortedSetArgv.Count.token
    · exact (base_rejects matched args request ((WireHistory.SortedScores.decode_iff ..).mpr h)).elim
    · simp [SortedSetArgv.Count.decode, matched]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.SortedScores.decode_iff ..).mp inherited)
    · exact .count ((SortedSetArgv.Count.decode_iff ..).mp selected)
  · rintro (⟨parsed⟩ | ⟨parsed⟩)
    · exact .inl ⟨inherited_unselected parsed, _, (WireHistory.SortedScores.decode_iff ..).mpr parsed, rfl⟩
    · exact .inr ⟨_, (SortedSetArgv.Count.decode_iff ..).mpr parsed, rfl⟩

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

theorem zcount_step_iff (config : Data.Lcs.Config) (sparseMaxBytes : Nat)
    (store next : Data.Store) (key : Key) (lower upper : Data.SortedSets.ScoreBound) (result : Response) :
    observedStep config sparseMaxBytes store (ofSortedSet (.zcount key lower upper)) result next ↔
      result = response (Data.SortedSets.step store (.zcount key lower upper)).1 ∧ next = store := by
  change WireHistory.SortedScores.observedStep config sparseMaxBytes store
    (WireHistory.SortedScores.ofSortedSet (.zcount key lower upper)) result next ↔ _
  rw [WireHistory.SortedScores.sortedSet_step_iff]
  simp only [Data.SortedSets.zcount_atomic_iff]
  constructor
  · rintro ⟨_, ⟨rfl, unchanged⟩, rfl⟩
    exact ⟨rfl, unchanged⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, ⟨rfl, rfl⟩, rfl⟩

end Silmaril.Proofs.Servers.Redis.WireHistory.SortedCount
