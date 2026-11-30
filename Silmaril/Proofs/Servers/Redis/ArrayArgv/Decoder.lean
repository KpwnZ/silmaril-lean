module

public import Silmaril.Servers.Redis.ArrayArgv.Defs
import Silmaril.Servers.Redis.ListArgv.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ArrayArgv

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.ArrayArgv

theorem name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = name.token := by
  constructor
  · intro h
    exact beq_iff_eq.mp (List.find?_some (p := fun n : Name => word == n.token) h)
  · rintro rfl
    cases name <;> rfl

theorem index_iff (word : Bytes) (value : Int) :
    index? word = some value ↔ Grammar.Index word value := by
  simp [index?, Grammar.Index, List.isEmpty_iff, List.drop_eq_nil_iff, ListArgv.decimal_iff]

private theorem decodeArgs_sound {name : Name} {args : List Bytes} {request : Data.Arrays.Command}
    (h : decodeArgs name args = .ok request) : Grammar.Arguments name args request := by
  unfold decodeArgs at h
  split at h
  · rename_i key word value rest
    cases idx : index? word <;> simp [idx, require, bind, Except.bind] at h
    cases h
    exact .arset idx
  · rename_i key args
    cases pairs : readPairs .armset some args with
    | error => simp [pairs, bind, Except.bind] at h
    | ok pairsList =>
      rcases pairsList with _ | ⟨⟨index, value⟩, rest⟩
      · simp [pairs, bind, Except.bind, throw] at h
      · simp [pairs, bind, Except.bind, pure, Except.pure] at h
        cases h
        exact .armset pairs
  · rename_i key word
    cases idx : index? word <;> simp [idx, require, bind, Except.bind] at h
    cases h
    exact .arget idx
  · rename_i key word rest
    cases idx : index? word <;> cases indices : rest.mapM index? <;>
      simp [idx, indices, require, bind, Except.bind] at h
    cases h
    exact .armget idx indices
  · rename_i key first last
    cases start : index? first <;> cases stop : index? last <;>
      simp [start, stop, require, bind, Except.bind] at h
    cases h
    exact .argetrange start stop
  · rename_i key word rest
    cases idx : index? word <;> cases indices : rest.mapM index? <;>
      simp [idx, indices, require, bind, Except.bind] at h
    cases h
    exact .ardel idx indices
  · rename_i key args
    cases pairs : readPairs .ardelrange index? args with
    | error => simp [pairs, bind, Except.bind] at h
    | ok pairsList =>
      rcases pairsList with _ | ⟨⟨start, stop⟩, rest⟩
      · simp [pairs, bind, Except.bind, throw] at h
      · simp [pairs, bind, Except.bind, pure, Except.pure] at h
        cases h
        exact .ardelrange pairs
  · cases h
    exact .arlen
  · cases h
    exact .arcount
  · cases h

private theorem decodeArgs_complete {name : Name} {args : List Bytes} {request : Data.Arrays.Command}
    (h : Grammar.Arguments name args request) : decodeArgs name args = .ok request := by
  cases h <;> simp [decodeArgs, *, require, bind, Except.bind, pure, Except.pure]

theorem decode_iff (argv : List Bytes) (request : Data.Arrays.Command) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => intro h; cases h
    | cons word args =>
      cases selected : name? (foldName word) with
      | none => simp [decode, selected]
      | some name =>
        intro h
        exact .command ((name_iff ..).mp selected)
          (decodeArgs_sound (by simpa [decode, selected] using h))
  · rintro ⟨token, parsed⟩
    simp [decode, (name_iff ..).mpr token, decodeArgs_complete parsed]

end Silmaril.Proofs.Servers.Redis.ArrayArgv
