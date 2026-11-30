module

public import Silmaril.Servers.Redis.FoundationArgv.Defs
import Silmaril.Servers.Redis.ListArgv.Thms
import Silmaril.Servers.Redis.StringArgv.Thms
import Silmaril.Servers.Redis.Syntax.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.FoundationArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.FoundationArgv

private theorem select_token (name : Name) (args : List Bytes) :
    select name.token args = some (.foundation name) := by
  cases name <;> rfl

private theorem name_sound {word : Bytes} {name : Name} (h : name? word = some name) :
    word = name.token :=
  of_decide_eq_true (List.find?_some (p := fun n => decide (word = Name.token n)) h)

private theorem select_sound {word : Bytes} {args : List Bytes} {name : Name}
    (h : select word args = some (.foundation name)) : word = name.token := by
  unfold select at h
  split at h
  · cases h
  · obtain ⟨n, found, same⟩ := Option.map_eq_some_iff.mp h
    exact Target.foundation.inj same ▸ name_sound found

private theorem readInteger_iff (name : Name) (word : Bytes) (value : Int) :
    readInteger name word = .ok value ↔ ListArgv.Grammar.Decimal word value := by
  cases read : ListArgv.decimal? word <;> simp [readInteger, read, ← ListArgv.decimal_iff]

private theorem args_sound {name : Name} {args : List Bytes} {request : Data.Command}
    (h : decodeArgs name args = .ok request) : Grammar.Arguments name args request := by
  unfold decodeArgs at h
  split at h
  · obtain rfl := Except.ok.inj h
    exact .append
  · obtain rfl := Except.ok.inj h
    exact .strlen
  · rename_i key first last
    cases start : readInteger .getrange first <;> simp [start, bind, Except.bind] at h
    rename_i startValue
    cases stop : readInteger .getrange last <;> simp [stop, pure, Except.pure] at h
    subst request
    exact .getrange ((readInteger_iff ..).mp start) ((readInteger_iff ..).mp stop)
  · rename_i key offset value
    cases index : readInteger .setrange offset <;> simp [index, bind, Except.bind, pure, Except.pure] at h
    subst request
    exact .setrange ((readInteger_iff ..).mp index)
  · obtain rfl := Except.ok.inj h
    exact .mget
  · split at h
    · rename_i pairs read
      obtain rfl := Except.ok.inj h
      exact .mset (StringArgv.pairs_iff.mp read)
    · cases h
  · cases h

private theorem args_complete {name : Name} {args : List Bytes} {request : Data.Command}
    (h : Grammar.Arguments name args request) : decodeArgs name args = .ok request := by
  cases h with
  | getrange first last =>
    simp [decodeArgs, (readInteger_iff ..).mpr first, (readInteger_iff ..).mpr last,
      bind, Except.bind, pure, Except.pure]
  | setrange offset =>
    simp [decodeArgs, (readInteger_iff ..).mpr offset, bind, Except.bind, pure, Except.pure]
  | mset pairs => simp [decodeArgs, StringArgv.pairs_iff.mpr pairs]
  | _ => rfl

theorem decode_iff (argv : List Bytes) (request : Data.Command) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · intro h
    cases argv with
    | nil => cases h
    | cons word args =>
      cases selected : select (foldName word) args with
      | none => simp [decode, selected] at h
      | some target =>
        cases target with
        | legacy =>
          cases parsed : Syntax.parse (word :: args) with
          | error reason => simp [decode, selected, parsed, Except.map, Except.mapError] at h
          | ok command =>
            simp [decode, selected, parsed, Except.map, Except.mapError] at h
            subst request
            exact .legacy selected ((Syntax.parse_iff ..).mp parsed)
        | foundation name =>
          exact .foundation (select_sound selected) (args_sound (by simpa [decode, selected] using h))
  · intro h
    cases h with
    | legacy selected parsed =>
      simp [decode, selected, (Syntax.parse_iff ..).mpr parsed, Except.map, Except.mapError]
    | foundation token args =>
      simp [decode, token, select_token, args_complete args]

end Silmaril.Proofs.Servers.Redis.FoundationArgv
