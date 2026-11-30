module

public import Silmaril.Servers.Redis.WireHistory.Keyspace.Defs
import Silmaril.Servers.Redis.KeyspaceArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Foundation.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.Keyspace

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.Keyspace

private theorem list_unselected (name : ListArgv.Name) :
    KeyspaceArgv.name? name.token = none := by cases name <;> rfl

private theorem hash_unselected (name : HashArgv.Name) :
    KeyspaceArgv.name? (ListArgv.ascii name.spelling) = none := by cases name <;> rfl

private theorem set_unselected (name : SetArgv.Name) :
    KeyspaceArgv.name? name.token = none := by cases name <;> rfl

private theorem string_unselected (name : StringArgv.Name) :
    KeyspaceArgv.name? name.token = none := by cases name <;> rfl

private theorem foundation_unselected (name : FoundationArgv.Name) :
    KeyspaceArgv.name? name.token = none := by cases name <;> rfl

private theorem legacy_unselected {word : Bytes} {args : List Bytes}
    (selected : FoundationArgv.select (foldName word) args = some .legacy) :
    KeyspaceArgv.name? (foldName word) = none := by
  cases found : KeyspaceArgv.name? (foldName word) with
  | none => rfl
  | some name =>
    rw [(KeyspaceArgv.name_iff ..).mp found] at selected
    cases name <;> cases selected

theorem inherited_unselected {argv : List Bytes} {request : WireHistory.Foundation.Request}
    (h : WireHistory.Foundation.Parses argv request) : KeyspaceArgv.decode argv = none := by
  cases h with
  | foundation parsed =>
    cases parsed with
    | legacy selected _ => simp [KeyspaceArgv.decode, legacy_unselected selected]
    | foundation token _ => simp [KeyspaceArgv.decode, token, foundation_unselected]
  | inherited parsed =>
    cases parsed with
    | legacy parsed =>
      cases parsed with
      | list parsed =>
        cases parsed with
        | command token _ => simp [KeyspaceArgv.decode, token, list_unselected]
      | hash parsed =>
        cases parsed with
        | command token _ =>
          unfold ListArgv.Keyword at token
          simp [KeyspaceArgv.decode, token, hash_unselected]
      | set parsed =>
        cases parsed with
        | command token _ => simp [KeyspaceArgv.decode, token, set_unselected]
    | string parsed =>
      cases parsed with
      | command token _ => simp [KeyspaceArgv.decode, token, string_unselected]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.Foundation.decode_iff ..).mp inherited)
    · exact .keyspace ((KeyspaceArgv.decode_iff ..).mp selected)
  · rintro (⟨parsed⟩ | ⟨parsed⟩)
    · exact .inl ⟨inherited_unselected parsed, _, (WireHistory.Foundation.decode_iff ..).mpr parsed, rfl⟩
    · exact .inr ⟨_, (KeyspaceArgv.decode_iff ..).mpr parsed, rfl⟩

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

end Silmaril.Proofs.Servers.Redis.WireHistory.Keyspace
