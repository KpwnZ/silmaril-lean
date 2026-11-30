module

public import Silmaril.Servers.Redis.WireHistory.Bitmaps.Defs
import Silmaril.Servers.Redis.BitmapArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Keyspace.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.Bitmaps

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.Bitmaps

private theorem list_unselected (name : ListArgv.Name) :
    BitmapArgv.name? name.token = none := by cases name <;> rfl

private theorem hash_unselected (name : HashArgv.Name) :
    BitmapArgv.name? (ListArgv.ascii name.spelling) = none := by cases name <;> rfl

private theorem set_unselected (name : SetArgv.Name) :
    BitmapArgv.name? name.token = none := by cases name <;> rfl

private theorem string_unselected (name : StringArgv.Name) :
    BitmapArgv.name? name.token = none := by cases name <;> rfl

private theorem foundation_unselected (name : FoundationArgv.Name) :
    BitmapArgv.name? name.token = none := by cases name <;> rfl

private theorem legacy_unselected {word : Bytes} {args : List Bytes}
    (selected : FoundationArgv.select (foldName word) args = some .legacy) :
    BitmapArgv.name? (foldName word) = none := by
  cases found : BitmapArgv.name? (foldName word) with
  | none => rfl
  | some name =>
    rw [(BitmapArgv.name_iff ..).mp found] at selected
    cases name <;> cases selected

private theorem foundationParse_unselected {argv : List Bytes} {request : WireHistory.Foundation.Request}
    (h : WireHistory.Foundation.Parses argv request) : BitmapArgv.decode argv = none := by
  cases h with
  | foundation parsed =>
    cases parsed with
    | legacy selected _ => simp [BitmapArgv.decode, legacy_unselected selected]
    | foundation token _ => simp [BitmapArgv.decode, token, foundation_unselected]
  | inherited parsed =>
    cases parsed with
    | legacy parsed =>
      cases parsed with
      | list parsed =>
        cases parsed with
        | command token _ => simp [BitmapArgv.decode, token, list_unselected]
      | hash parsed =>
        cases parsed with
        | command token _ =>
          unfold ListArgv.Keyword at token
          simp [BitmapArgv.decode, token, hash_unselected]
      | set parsed =>
        cases parsed with
        | command token _ => simp [BitmapArgv.decode, token, set_unselected]
    | string parsed =>
      cases parsed with
      | command token _ => simp [BitmapArgv.decode, token, string_unselected]

private theorem keyspace_unselected (name : KeyspaceArgv.Name) :
    BitmapArgv.name? name.token = none := by cases name <;> rfl

theorem inherited_unselected {argv : List Bytes} {request : WireHistory.Keyspace.Request}
    (h : WireHistory.Keyspace.Parses argv request) : BitmapArgv.decode argv = none := by
  cases h with
  | inherited parsed => exact foundationParse_unselected parsed
  | keyspace parsed =>
    cases parsed with
    | command token _ => simp [BitmapArgv.decode, token, keyspace_unselected]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.Keyspace.decode_iff ..).mp inherited)
    · exact .bitmap ((BitmapArgv.decode_iff ..).mp selected)
  · rintro (⟨parsed⟩ | ⟨parsed⟩)
    · exact .inl ⟨inherited_unselected parsed, _, (WireHistory.Keyspace.decode_iff ..).mpr parsed, rfl⟩
    · exact .inr ⟨_, (BitmapArgv.decode_iff ..).mpr parsed, rfl⟩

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

end Silmaril.Proofs.Servers.Redis.WireHistory.Bitmaps
