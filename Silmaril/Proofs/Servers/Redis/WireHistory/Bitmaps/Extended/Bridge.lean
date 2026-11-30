module

public import Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended.Defs
import Silmaril.Servers.Redis.BitmapArgv.Extended.Thms
import Silmaril.Servers.Redis.WireHistory.Bitmaps.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.Bitmaps.Extended

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended

private theorem base_rejects {word : Bytes} {name : BitmapArgv.Extended.Name}
    (token : foldName word = name.token) (args : List Bytes) (request : Request) :
    WireHistory.Bitmaps.decode (word :: args) ≠ .ok request := by
  have bitmap : BitmapArgv.name? name.token = none := by cases name <;> rfl
  have keyspace : KeyspaceArgv.name? name.token = none := by cases name <;> rfl
  have foundation : FoundationArgv.select name.token args = none := by cases name <;> rfl
  have strings : StringArgv.Internal.name? name.token = none := by cases name <;> rfl
  have legacy : WireHistory.dispatch? name.token = none := by cases name <;> rfl
  simp [WireHistory.Bitmaps.decode, WireHistory.Keyspace.decode, WireHistory.Foundation.decode,
    WireHistory.Strings.decode, WireHistory.decode, WireHistory.routeWith,
    BitmapArgv.decode, KeyspaceArgv.decode, FoundationArgv.decode, StringArgv.decode,
    token, bitmap, keyspace, foundation, strings, legacy, Except.map, Except.mapError]

theorem inherited_unselected {argv : List Bytes} {request : Request}
    (h : WireHistory.Bitmaps.Parses argv request) : BitmapArgv.Extended.decode argv = none := by
  cases argv with
  | nil => rfl
  | cons word args =>
    cases selected : BitmapArgv.Extended.name? (foldName word) with
    | none => simp [BitmapArgv.Extended.decode, selected]
    | some name =>
      exact (base_rejects ((BitmapArgv.Extended.name_iff ..).mp selected) args request
        ((WireHistory.Bitmaps.decode_iff ..).mpr h)).elim

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.Bitmaps.decode_iff ..).mp inherited)
    · exact .bitmap ((BitmapArgv.Extended.decode_iff ..).mp selected)
  · rintro (⟨parsed⟩ | ⟨parsed⟩)
    · exact .inl ⟨inherited_unselected parsed, _, (WireHistory.Bitmaps.decode_iff ..).mpr parsed, rfl⟩
    · exact .inr ⟨_, (BitmapArgv.Extended.decode_iff ..).mpr parsed, rfl⟩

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

end Silmaril.Proofs.Servers.Redis.WireHistory.Bitmaps.Extended
