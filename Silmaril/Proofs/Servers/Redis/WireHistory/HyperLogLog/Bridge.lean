module

public import Silmaril.Servers.Redis.WireHistory.HyperLogLog.Defs
import Silmaril.Servers.Redis.WireHistory.PackedBitfields.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.HllArgv.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.HyperLogLog

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.HyperLogLog

private theorem base_rejects {word : Bytes} (token : foldName word = HllArgv.token)
    (args : List Bytes) (request : WireHistory.PackedBitfields.Request) :
    WireHistory.PackedBitfields.decode (word :: args) ≠ .ok request := by
  simp [WireHistory.PackedBitfields.decode, PackedBitfieldArgv.decode,
    WireHistory.Arrays.decode, ArrayArgv.decode,
    WireHistory.Streams.decode, StreamArgv.decode,
    WireHistory.SortedSets.decode, SortedSetArgv.decode,
    WireHistory.Bitmaps.Extended.decode, WireHistory.Bitmaps.decode, BitmapArgv.Extended.decode,
    WireHistory.Keyspace.decode, WireHistory.Foundation.decode,
    WireHistory.Strings.decode, WireHistory.decode, WireHistory.routeWith,
    BitmapArgv.decode, KeyspaceArgv.decode, FoundationArgv.decode, StringArgv.decode,
    token, show PackedBitfieldArgv.name? HllArgv.token = none from rfl,
    show ArrayArgv.name? HllArgv.token = none from rfl,
    show StreamArgv.name? HllArgv.token = none from rfl,
    show SortedSetArgv.name? HllArgv.token = none from rfl,
    show BitmapArgv.Extended.name? HllArgv.token = none from rfl,
    show BitmapArgv.name? HllArgv.token = none from rfl,
    show KeyspaceArgv.name? HllArgv.token = none from rfl,
    show FoundationArgv.select HllArgv.token args = none from rfl,
    show StringArgv.Internal.name? HllArgv.token = none from rfl,
    show WireHistory.dispatch? HllArgv.token = none from rfl, Except.map, Except.mapError]

theorem inherited_unselected {argv : List Bytes} {request : WireHistory.PackedBitfields.Request}
    (h : WireHistory.PackedBitfields.Parses argv request) : HllArgv.decode argv = none := by
  cases argv with
  | nil => rfl
  | cons word args =>
    by_cases token : foldName word = HllArgv.token
    · exact (base_rejects token args request ((WireHistory.PackedBitfields.decode_iff ..).mpr h)).elim
    · simp [HllArgv.decode, token]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.PackedBitfields.decode_iff ..).mp inherited)
    · exact .pfadd ((HllArgv.decode_iff ..).mp selected)
  · rintro (⟨parsed⟩ | ⟨parsed⟩)
    · exact .inl ⟨inherited_unselected parsed, _, (WireHistory.PackedBitfields.decode_iff ..).mpr parsed, rfl⟩
    · exact .inr ⟨_, (HllArgv.decode_iff ..).mpr parsed, rfl⟩

theorem decodeFrame_iff (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ decode argv = result := by
  constructor
  · cases read : Wire.readFrame bytes with
    | error reason => simp [WireHistory.decodeFrameWith, read]
    | ok pair =>
      obtain ⟨argv, suffix⟩ := pair
      intro decoded
      simp [WireHistory.decodeFrameWith, read] at decoded
      obtain ⟨parsed, rfl⟩ := decoded
      obtain ⟨frame, framed, joined⟩ := (Wire.readFrame_iff ..).mp read
      exact ⟨frame, argv, framed, joined, parsed⟩
  · rintro ⟨frame, argv, framed, joined, parsed⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨frame, framed, joined⟩
    simp [WireHistory.decodeFrameWith, read, parsed]

theorem pfaddStep_iff (limits : Data.Limits) (sparseMaxBytes : Nat) (store next : Data.Store)
    (request : Data.HyperLogLog.Command) (reply : Response) :
    pfaddStep limits sparseMaxBytes store request = some (reply, next) ↔
      Data.ResponseAdapter.atomic pfaddError
        (fun before command => Data.HyperLogLog.atomic limits sparseMaxBytes before (.inr command))
        store request reply next := by
  simp only [pfaddStep, Option.map_eq_some_iff, Data.ResponseAdapter.atomic, Data.HyperLogLog.atomic]
  constructor
  · rintro ⟨⟨original, final⟩, step, mapped⟩
    obtain ⟨sameReply, sameStore⟩ := Prod.mk.inj mapped
    exact ⟨original, sameStore ▸ step, sameReply⟩
  · rintro ⟨original, step, rfl⟩
    exact ⟨(original, next), step, rfl⟩

theorem observedStep_eq (limits : Data.Limits) (sparseMaxBytes : Nat) :
    observedStep limits sparseMaxBytes = WireHistory.HyperLogLog.atomic limits sparseMaxBytes := by
  funext store request reply next
  cases request with
  | inl request =>
    simp [observedStep, WireHistory.HyperLogLog.atomic, Data.Sequential.sumAtomic, WireHistory.PackedBitfields.observedStep_eq]
  | inr request => exact propext (pfaddStep_iff limits sparseMaxBytes store next request reply)

end Silmaril.Proofs.Servers.Redis.WireHistory.HyperLogLog
