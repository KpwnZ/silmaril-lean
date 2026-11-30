module

public import Silmaril.Servers.Redis.WireHistory.Arrays.Defs
import Silmaril.Servers.Redis.WireHistory.Streams.Thms
import Silmaril.Servers.Redis.WireHistory.SortedSets.Thms
import Silmaril.Servers.Redis.ArrayArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.Arrays

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.Arrays

private theorem base_rejects {word : Bytes} {name : ArrayArgv.Name}
    (token : foldName word = name.token) (args : List Bytes) (request : WireHistory.Streams.Request) :
    WireHistory.Streams.decode (word :: args) ≠ .ok request := by
  have stream : StreamArgv.name? name.token = none := by cases name <;> rfl
  have sortedSet : SortedSetArgv.name? name.token = none := by cases name <;> rfl
  have extended : BitmapArgv.Extended.name? name.token = none := by cases name <;> rfl
  have bitmap : BitmapArgv.name? name.token = none := by cases name <;> rfl
  have keyspace : KeyspaceArgv.name? name.token = none := by cases name <;> rfl
  have foundation : FoundationArgv.select name.token args = none := by cases name <;> rfl
  have strings : StringArgv.Internal.name? name.token = none := by cases name <;> rfl
  have legacy : WireHistory.dispatch? name.token = none := by cases name <;> rfl
  simp [WireHistory.Streams.decode, StreamArgv.decode, stream,
    WireHistory.SortedSets.decode, SortedSetArgv.decode, sortedSet,
    WireHistory.Bitmaps.Extended.decode, WireHistory.Bitmaps.decode, BitmapArgv.Extended.decode,
    WireHistory.Keyspace.decode, WireHistory.Foundation.decode,
    WireHistory.Strings.decode, WireHistory.decode, WireHistory.routeWith,
    BitmapArgv.decode, KeyspaceArgv.decode, FoundationArgv.decode, StringArgv.decode,
    token, extended, bitmap, keyspace, foundation, strings, legacy, Except.map, Except.mapError]

theorem inherited_unselected {argv : List Bytes} {request : WireHistory.Streams.Request}
    (h : WireHistory.Streams.Parses argv request) : ArrayArgv.decode argv = none := by
  cases argv with
  | nil => rfl
  | cons word args =>
    cases selected : ArrayArgv.name? (foldName word) with
    | none => simp [ArrayArgv.decode, selected]
    | some name =>
      exact (base_rejects ((ArrayArgv.name_iff ..).mp selected) args request
        ((WireHistory.Streams.decode_iff ..).mpr h)).elim

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.Streams.decode_iff ..).mp inherited)
    · exact .array ((ArrayArgv.decode_iff ..).mp selected)
  · rintro (⟨parsed⟩ | ⟨parsed⟩)
    · exact .inl ⟨inherited_unselected parsed, _, (WireHistory.Streams.decode_iff ..).mpr parsed, rfl⟩
    · exact .inr ⟨_, (ArrayArgv.decode_iff ..).mpr parsed, rfl⟩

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

theorem array_step_iff (limits : Data.Limits) (store next : Data.Store)
    (request : Data.Arrays.Command) (reply : Response) :
    observedStep limits store (.inr request) reply next ↔
      ((Data.Arrays.step store request).1.mapError arrayError, (Data.Arrays.step store request).2) =
        (reply, next) := by
  change (∃ original, Data.Arrays.step store request = (original, next) ∧
    original.mapError arrayError = reply) ↔ _
  constructor
  · rintro ⟨original, h, rfl⟩
    simp [h]
  · intro h
    obtain ⟨mapped, final⟩ := Prod.mk.inj h
    exact ⟨_, by simp [← final], mapped⟩

end Silmaril.Proofs.Servers.Redis.WireHistory.Arrays
