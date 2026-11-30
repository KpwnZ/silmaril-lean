module

public import Silmaril.Servers.Redis.WireHistory.PackedBitfields.Defs
import Silmaril.Servers.Redis.WireHistory.Arrays.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.PackedBitfieldArgv.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.PackedBitfields

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.PackedBitfields

private theorem base_rejects {word : Bytes} {name : PackedBitfieldArgv.Name}
    (token : foldName word = name.token) (args : List Bytes) (request : WireHistory.Arrays.Request) :
    WireHistory.Arrays.decode (word :: args) ≠ .ok request := by
  have arrays : ArrayArgv.name? name.token = none := by cases name <;> rfl
  have streams : StreamArgv.name? name.token = none := by cases name <;> rfl
  have sortedSets : SortedSetArgv.name? name.token = none := by cases name <;> rfl
  have extended : BitmapArgv.Extended.name? name.token = none := by cases name <;> rfl
  have bitmap : BitmapArgv.name? name.token = none := by cases name <;> rfl
  have keyspace : KeyspaceArgv.name? name.token = none := by cases name <;> rfl
  have foundation : FoundationArgv.select name.token args = none := by cases name <;> rfl
  have strings : StringArgv.Internal.name? name.token = none := by cases name <;> rfl
  have legacy : WireHistory.dispatch? name.token = none := by cases name <;> rfl
  simp [WireHistory.Arrays.decode, ArrayArgv.decode, arrays,
    WireHistory.Streams.decode, StreamArgv.decode, streams,
    WireHistory.SortedSets.decode, SortedSetArgv.decode, sortedSets,
    WireHistory.Bitmaps.Extended.decode, WireHistory.Bitmaps.decode, BitmapArgv.Extended.decode,
    WireHistory.Keyspace.decode, WireHistory.Foundation.decode,
    WireHistory.Strings.decode, WireHistory.decode, WireHistory.routeWith,
    BitmapArgv.decode, KeyspaceArgv.decode, FoundationArgv.decode, StringArgv.decode,
    token, extended, bitmap, keyspace, foundation, strings, legacy, Except.map, Except.mapError]

theorem inherited_unselected {argv : List Bytes} {request : WireHistory.Arrays.Request}
    (h : WireHistory.Arrays.Parses argv request) : PackedBitfieldArgv.decode argv = none := by
  cases argv with
  | nil => rfl
  | cons word args =>
    cases selected : PackedBitfieldArgv.name? (foldName word) with
    | none => simp [PackedBitfieldArgv.decode, selected]
    | some name =>
      exact (base_rejects ((PackedBitfieldArgv.name_iff ..).mp selected) args request
        ((WireHistory.Arrays.decode_iff ..).mpr h)).elim

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.Arrays.decode_iff ..).mp inherited)
    · exact .packed ((PackedBitfieldArgv.decode_iff ..).mp selected)
  · rintro (⟨parsed⟩ | ⟨parsed⟩)
    · exact .inl ⟨inherited_unselected parsed, _, (WireHistory.Arrays.decode_iff ..).mpr parsed, rfl⟩
    · exact .inr ⟨_, (PackedBitfieldArgv.decode_iff ..).mpr parsed, rfl⟩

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

theorem packed_response_iff (limits : Data.Limits) (store next : Data.Store)
    (request : Data.PackedBitfields.Command) (reply : Response) :
    observedStep limits store (.inr request) reply next ↔
      ((Data.PackedBitfields.step limits store request).1.mapError packedError,
        (Data.PackedBitfields.step limits store request).2) = (reply, next) := by
  change (∃ original, Data.PackedBitfields.step limits store request = (original, next) ∧
    original.mapError packedError = reply) ↔ _
  constructor
  · rintro ⟨original, h, rfl⟩
    simp [h]
  · intro h
    obtain ⟨mapped, final⟩ := Prod.mk.inj h
    exact ⟨_, by simp [← final], mapped⟩

end Silmaril.Proofs.Servers.Redis.WireHistory.PackedBitfields
