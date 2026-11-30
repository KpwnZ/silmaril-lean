module

public import Silmaril.Servers.Redis.BitmapArgv.Extended.Defs
import Silmaril.Servers.Redis.BitmapArgv.Thms
import Silmaril.Servers.Redis.ListArgv.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.BitmapArgv.Extended

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.BitmapArgv.Extended
open Data.Bitmaps (Operation PosRange RangeUnit)
open ListArgv (Keyword)
open ListArgv.Grammar (Signed)

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token := by
  cases name with
  | bitpos =>
    by_cases h : word = Name.bitpos.token
    · simp [name?, h]
    · by_cases other : word = Name.bitop.token <;> simp [name?, h, other]
  | bitop =>
    by_cases h : word = Name.bitpos.token
    · rw [h]
      decide
    · simp [name?, h]

theorem operation_iff (word : Bytes) (op : Operation) :
    operation? word = some op ↔ Keyword word (operationSpelling op) := by
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun op =>
      decide (Keyword word (operationSpelling op))) h)
  · intro h
    unfold Keyword at h
    cases op <;> simp [operation?, Keyword, h, operationSpelling, List.find?] <;> decide

theorem readInt_iff (reason : Error) (word : Bytes) (value : Int) :
    readInt reason word = .ok value ↔ Signed word value := by
  cases read : ListArgv.signed? word <;> simp [readInt, read, ← ListArgv.signed_iff]

theorem readUnit_iff (word : Bytes) (unit : RangeUnit) :
    readUnit word = .ok unit ↔ BitmapArgv.Grammar.UnitToken word unit := by
  cases read : BitmapArgv.readUnit word <;>
    simp [readUnit, read, Except.mapError, ← BitmapArgv.readUnit_iff]

private theorem position_sound {tail : List Bytes} {range : PosRange}
    (h : readPosition tail = .ok range) : Grammar.Position tail range := by
  unfold readPosition at h
  split at h
  · cases h
    exact .whole
  · rename_i first
    cases start : readInt .rangeInteger first <;> simp [start, bind, Except.bind, pure, Except.pure] at h
    subst range
    exact .from ((readInt_iff ..).mp start)
  · rename_i first last
    cases start : readInt .rangeInteger first <;> simp [start, bind, Except.bind] at h
    cases stop : readInt .rangeInteger last <;> simp [stop, pure, Except.pure] at h
    subst range
    exact .bytes ((readInt_iff ..).mp start) ((readInt_iff ..).mp stop)
  · rename_i first last word
    cases start : readInt .rangeInteger first <;> simp [start, bind, Except.bind] at h
    cases mode : readUnit word <;> simp [mode] at h
    cases stop : readInt .rangeInteger last <;> simp [stop, pure, Except.pure] at h
    subst range
    exact .bounded ((readInt_iff ..).mp start) ((readInt_iff ..).mp stop) ((readUnit_iff ..).mp mode)
  · cases h

private theorem position_complete {tail : List Bytes} {range : PosRange}
    (h : Grammar.Position tail range) : readPosition tail = .ok range := by
  cases h with
  | whole => rfl
  | «from» start => simp [readPosition, (readInt_iff ..).mpr start, bind, Except.bind, pure, Except.pure]
  | bytes start stop => simp [readPosition, (readInt_iff ..).mpr start, (readInt_iff ..).mpr stop,
      bind, Except.bind, pure, Except.pure]
  | bounded start stop unit => simp [readPosition, (readInt_iff ..).mpr start, (readInt_iff ..).mpr stop,
      (readUnit_iff ..).mpr unit, bind, Except.bind, pure, Except.pure]

theorem readPosition_iff (tail : List Bytes) (range : PosRange) :
    readPosition tail = .ok range ↔ Grammar.Position tail range :=
  ⟨position_sound, position_complete⟩

private theorem args_sound {name : Name} {args : List Bytes} {request : Data.Bitmaps.Command}
    (h : decodeArgs name args = .ok request) : Grammar.Arguments name args request := by
  unfold decodeArgs at h
  split at h
  · rename_i key bit tail
    cases value : readInt .bitInteger bit <;> simp [value, bind, Except.bind] at h
    cases range : readPosition tail <;> simp [range, pure, Except.pure] at h
    subst request
    exact .bitpos ((readInt_iff ..).mp value) (position_sound range)
  · rename_i word dest first more
    cases selected : operation? word <;> simp [selected] at h
    split at h
    · cases h
      exact .bitop ((operation_iff ..).mp selected) ‹_›
    · cases h
  · cases h

private theorem args_complete {name : Name} {args : List Bytes} {request : Data.Bitmaps.Command}
    (h : Grammar.Arguments name args request) : decodeArgs name args = .ok request := by
  cases h with
  | bitpos value range => simp [decodeArgs, (readInt_iff ..).mpr value, position_complete range,
      bind, Except.bind, pure, Except.pure]
  | bitop token sources => simp [decodeArgs, (operation_iff ..).mpr token, sources]

theorem decode_iff (argv : List Bytes) (request : Data.Bitmaps.Command) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => intro h; cases h
    | cons word args =>
      cases selected : name? (foldName word) with
      | none => simp [decode, selected]
      | some name =>
        intro h
        exact .command ((name_iff ..).mp selected) (args_sound (by simpa [decode, selected] using h))
  · rintro ⟨token, args⟩
    simp [decode, (name_iff ..).mpr token, args_complete args]

end Silmaril.Proofs.Servers.Redis.BitmapArgv.Extended
