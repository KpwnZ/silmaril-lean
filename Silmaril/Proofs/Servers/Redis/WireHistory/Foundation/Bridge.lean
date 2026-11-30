module

public import Silmaril.Servers.Redis.WireHistory.Foundation.Defs
import Silmaril.Servers.Redis.FoundationArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Strings.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.Foundation

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.Foundation

private theorem list_unselected (name : ListArgv.Name) (args : List Bytes) :
    FoundationArgv.select name.token args = none := by
  cases name <;> rfl

private theorem hash_unselected (name : HashArgv.Name) (args : List Bytes) :
    FoundationArgv.select (ListArgv.ascii name.spelling) args = none := by
  cases name <;> rfl

private theorem set_unselected (name : SetArgv.Name) (args : List Bytes) :
    FoundationArgv.select name.token args = none := by
  cases name <;> rfl

private theorem string_unselected {name : StringArgv.Name} {args : List Bytes}
    {command : Data.Strings.Command} (h : StringArgv.Grammar.Arguments name args command) :
    FoundationArgv.select name.token args = none := by
  cases h <;> try rfl
  case set options =>
    cases options with
    | get first | condition first | getFirst first _ | getLast first _ => cases first <;> rfl

theorem inherited_unselected {argv : List Bytes} {request : Request}
    (h : WireHistory.Strings.Parses argv request) : FoundationArgv.decode argv = none := by
  cases h with
  | legacy parsed =>
    cases parsed with
    | list parsed =>
      cases parsed with
      | command token args => simp [FoundationArgv.decode, token, list_unselected]
    | hash parsed =>
      cases parsed with
      | command token args =>
        unfold ListArgv.Keyword at token
        simp [FoundationArgv.decode, token, hash_unselected]
    | set parsed =>
      cases parsed with
      | command token args => simp [FoundationArgv.decode, token, set_unselected]
  | string parsed =>
    cases parsed with
    | command token args => simp [FoundationArgv.decode, token, string_unselected args]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.Strings.decode_iff ..).mp inherited)
    · exact .foundation ((FoundationArgv.decode_iff ..).mp selected)
  · intro h
    cases h with
    | inherited parsed =>
      exact .inl ⟨inherited_unselected parsed, _, (WireHistory.Strings.decode_iff ..).mpr parsed, rfl⟩
    | foundation parsed =>
      exact .inr ⟨_, (FoundationArgv.decode_iff ..).mpr parsed, rfl⟩

theorem decodeFrame_iff (bytes rest : Bytes) (request : Request) :
    decodeFrame bytes = .ok (.ok request, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ Parses argv request := by
  constructor
  · intro decoded
    cases read : Wire.readFrame bytes with
    | error reason => simp [WireHistory.decodeFrameWith, read] at decoded
    | ok result =>
      obtain ⟨argv, suffix⟩ := result
      simp [WireHistory.decodeFrameWith, read] at decoded
      obtain ⟨parsed, rfl⟩ := decoded
      obtain ⟨frame, framed, joined⟩ := (Wire.readFrame_iff ..).mp read
      exact ⟨frame, argv, framed, joined, (decode_iff ..).mp parsed⟩
  · rintro ⟨frame, argv, framed, joined, parsed⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨frame, framed, joined⟩
    simp [WireHistory.decodeFrameWith, read, (decode_iff ..).mpr parsed]

end Silmaril.Proofs.Servers.Redis.WireHistory.Foundation
