module

public import Silmaril.Servers.Redis.WireHistory.SortedSets.Defs
import all Silmaril.Servers.Redis.Data.SortedSets.Defs
import Silmaril.Servers.Redis.SortedSetArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.SortedSets

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.SortedSets

private theorem base_rejects {word : Bytes} {name : SortedSetArgv.Name}
    (token : foldName word = name.token) (args : List Bytes) (request : WireHistory.Bitmaps.Extended.Request) :
    WireHistory.Bitmaps.Extended.decode (word :: args) ≠ .ok request := by
  have extended : BitmapArgv.Extended.name? name.token = none := by cases name <;> rfl
  have bitmap : BitmapArgv.name? name.token = none := by cases name <;> rfl
  have keyspace : KeyspaceArgv.name? name.token = none := by cases name <;> rfl
  have foundation : FoundationArgv.select name.token args = none := by cases name <;> rfl
  have strings : StringArgv.Internal.name? name.token = none := by cases name <;> rfl
  have legacy : WireHistory.dispatch? name.token = none := by cases name <;> rfl
  simp [WireHistory.Bitmaps.Extended.decode, WireHistory.Bitmaps.decode, BitmapArgv.Extended.decode,
    WireHistory.Keyspace.decode, WireHistory.Foundation.decode,
    WireHistory.Strings.decode, WireHistory.decode, WireHistory.routeWith,
    BitmapArgv.decode, KeyspaceArgv.decode, FoundationArgv.decode, StringArgv.decode,
    token, extended, bitmap, keyspace, foundation, strings, legacy, Except.map, Except.mapError]

theorem inherited_unselected {argv : List Bytes} {request : WireHistory.Bitmaps.Extended.Request}
    (h : WireHistory.Bitmaps.Extended.Parses argv request) : SortedSetArgv.decode argv = none := by
  cases argv with
  | nil => rfl
  | cons word args =>
    cases selected : SortedSetArgv.name? (foldName word) with
    | none => simp [SortedSetArgv.decode, selected]
    | some name =>
      exact (base_rejects ((SortedSetArgv.name_iff ..).mp selected) args request
        ((WireHistory.Bitmaps.Extended.decode_iff ..).mpr h)).elim

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.Bitmaps.Extended.decode_iff ..).mp inherited)
    · exact .sortedSet ((SortedSetArgv.decode_iff ..).mp selected)
  · rintro (⟨parsed⟩ | ⟨parsed⟩)
    · exact .inl ⟨inherited_unselected parsed, _, (WireHistory.Bitmaps.Extended.decode_iff ..).mpr parsed, rfl⟩
    · exact .inr ⟨_, (SortedSetArgv.decode_iff ..).mpr parsed, rfl⟩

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

theorem sortedSet_step_iff (limits : Data.Limits) (store next : Data.Store)
    (request : Data.SortedSets.Command) (reply : Data.Response) :
    observedStep limits store (.inr request) reply next ↔
      Data.SortedSets.step store request = (reply, next) := Iff.rfl

end Silmaril.Proofs.Servers.Redis.WireHistory.SortedSets
