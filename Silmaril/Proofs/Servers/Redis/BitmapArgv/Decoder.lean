module

public import Silmaril.Servers.Redis.BitmapArgv.Defs
import Silmaril.Servers.Redis.ListArgv.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.BitmapArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.BitmapArgv
open Data.Bitmaps (RangeUnit)
open ListArgv (Keyword)
open ListArgv.Grammar (Signed)

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token := by
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun n => decide (word = Name.token n)) h)
  · rintro rfl
    cases name <;> rfl

theorem readInteger_iff (reason : Error) (word : Bytes) (value : Int) :
    readInteger reason word = .ok value ↔ Signed word value := by
  cases read : ListArgv.signed? word <;>
    simp [readInteger, read, ← ListArgv.signed_iff]

theorem readUnit_iff (word : Bytes) (unit : RangeUnit) :
    readUnit word = .ok unit ↔ Grammar.UnitToken word unit := by
  have distinct : Keyword word "BYTE" → ¬ Keyword word "BIT" := by
    intro byte bit
    exact (by decide : ListArgv.ascii "BYTE" ≠ ListArgv.ascii "BIT") (byte.symm.trans bit)
  constructor
  · intro h
    unfold readUnit at h
    split at h
    · cases h
      exact .byte ‹_›
    · split at h
      · cases h
        exact .bit ‹_›
      · cases h
  · intro h
    cases h with
    | byte token => simp [readUnit, token]
    | bit token =>
      have notByte : ¬ Keyword word "BYTE" := fun byte => distinct byte token
      simp [readUnit, token, notByte]

private theorem args_sound {name : Name} {args : List Bytes} {request : Data.Bitmaps.Command}
    (h : decodeArgs name args = .ok request) : Grammar.Arguments name args request := by
  unfold decodeArgs at h
  split at h
  · rename_i key word
    cases offset : readInteger .offsetInteger word <;> simp [offset, bind, Except.bind, pure, Except.pure] at h
    subst request
    exact .getbit ((readInteger_iff ..).mp offset)
  · rename_i key word bit
    cases offset : readInteger .offsetInteger word <;> simp [offset, bind, Except.bind] at h
    cases value : readInteger .bitInteger bit <;> simp [value, pure, Except.pure] at h
    subst request
    exact .setbit ((readInteger_iff ..).mp offset) ((readInteger_iff ..).mp value)
  · cases h
    exact .count
  · rename_i key first last
    cases start : readInteger .rangeInteger first <;>
      simp [readRange, start, bind, Except.bind, Functor.map, Except.map] at h
    cases stop : readInteger .rangeInteger last <;> simp [stop, pure, Except.pure] at h
    subst request
    exact .countBytes ((readInteger_iff ..).mp start) ((readInteger_iff ..).mp stop)
  · rename_i key first last word
    cases start : readInteger .rangeInteger first <;>
      simp [readRange, start, bind, Except.bind, Functor.map, Except.map] at h
    cases stop : readInteger .rangeInteger last <;> simp [stop] at h
    cases unit : readUnit word <;> simp [unit, pure, Except.pure] at h
    subst request
    exact .countIn ((readInteger_iff ..).mp start) ((readInteger_iff ..).mp stop)
      ((readUnit_iff ..).mp unit)
  · cases h
  · cases h

private theorem args_complete {name : Name} {args : List Bytes} {request : Data.Bitmaps.Command}
    (h : Grammar.Arguments name args request) : decodeArgs name args = .ok request := by
  cases h with
  | getbit offset => simp [decodeArgs, (readInteger_iff ..).mpr offset, bind, Except.bind,
      pure, Except.pure]
  | setbit offset value => simp [decodeArgs, (readInteger_iff ..).mpr offset,
      (readInteger_iff ..).mpr value, bind, Except.bind, pure, Except.pure]
  | count => rfl
  | countBytes start stop => simp [decodeArgs, readRange, (readInteger_iff ..).mpr start,
      (readInteger_iff ..).mpr stop, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  | countIn start stop unit => simp [decodeArgs, readRange, (readInteger_iff ..).mpr start,
      (readInteger_iff ..).mpr stop, (readUnit_iff ..).mpr unit, bind, Except.bind, pure,
      Except.pure, Functor.map, Except.map]

theorem decode_iff (argv : List Bytes) (request : Data.Bitmaps.Command) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => intro h; cases h
    | cons word args =>
      cases found : name? (foldName word) with
      | none => simp [decode, found]
      | some name =>
        intro h
        exact .command ((name_iff ..).mp found) (args_sound (by simpa [decode, found] using h))
  · rintro ⟨token, args⟩
    simp [decode, (name_iff ..).mpr token, args_complete args]

end Silmaril.Proofs.Servers.Redis.BitmapArgv
