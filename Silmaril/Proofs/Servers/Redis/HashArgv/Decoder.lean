module

public import Silmaril.Servers.Redis.HashArgv.Defs
import Silmaril.Servers.Redis.ListArgv.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.HashArgv

open Silmaril.Servers Silmaril.Servers.Redis
open Silmaril.Servers.Redis.HashArgv
open Silmaril.Servers.Redis.HashArgv.Grammar
open Silmaril.Servers.Redis.ListArgv (ascii Keyword)
open Silmaril.Servers.Redis.Data.Hash (Field)

theorem lookup_name_iff (word : Bytes) (name : Name) :
    name? word = some name ↔ word = ascii name.spelling := by
  constructor
  · intro found
    exact of_decide_eq_true (List.find?_some
      (p := fun candidate => decide (word = ascii (Name.spelling candidate))) found)
  · rintro rfl
    cases name <;> decide

private theorem name_iff (word : Bytes) (name : Name) :
    name? (foldName word) = some name ↔ Keyword word name.spelling :=
  lookup_name_iff _ _

theorem readCount_iff (name : Name) (max : Int) (word : Bytes) (n : Nat) :
    readCount name max word = .ok n ↔ Count max word n := by
  constructor
  · unfold readCount
    split
    · rename_i value lexical
      split
      · rename_i bounds
        intro h
        obtain rfl := Except.ok.inj h
        have cast : (value.toNat : Int) = value := Int.toNat_of_nonneg (by omega)
        refine ⟨?_, by omega, by omega⟩
        rw [cast]
        exact (ListArgv.signed_iff ..).mp lexical
      · simp
    · simp
  · rintro ⟨lexical, positive, bound⟩
    have lower : 1 ≤ (n : Int) := by omega
    simp [readCount, (ListArgv.signed_iff ..).mpr lexical, lower, bound]

private theorem flatten_length (fields : List Field) : (flatten fields).length = 2 * fields.length := by
  induction fields with
  | nil => rfl
  | cons field fields ih =>
    rcases field with ⟨field, value⟩
    change (flatten fields).length + 1 + 1 = 2 * (fields.length + 1)
    omega

private theorem takePairs_sound {count : Nat} {args : List Bytes} {fields : List Field} {rest : List Bytes}
    (h : takePairs count args = some (fields, rest)) :
    args = flatten fields ++ rest ∧ fields.length = count := by
  induction count generalizing args fields with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact ⟨rfl, rfl⟩
  | succ count ih =>
    cases args with
    | nil => simp [takePairs] at h
    | cons field args =>
      cases args with
      | nil => simp [takePairs] at h
      | cons value args =>
        rw [takePairs, Option.map_eq_some_iff] at h
        obtain ⟨⟨more, remaining⟩, read, shape⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj shape
        obtain ⟨rfl, length⟩ := ih read
        exact ⟨rfl, congrArg Nat.succ length⟩

private theorem takePairs_complete (fields : List Field) (rest : List Bytes) :
    takePairs fields.length (flatten fields ++ rest) = some (fields, rest) := by
  induction fields with
  | nil => rfl
  | cons first fields ih =>
    rcases first with ⟨field, value⟩
    change (takePairs fields.length (flatten fields ++ rest)).map _ = _
    rw [ih]
    rfl

private theorem readBindings_iff (name : Name) (args : List Bytes) (fields : List Field) :
    readBindings name args = .ok fields ↔ args = flatten fields := by
  constructor
  · unfold readBindings
    split
    · rename_i read
      intro h
      obtain rfl := Except.ok.inj h
      simpa using (takePairs_sound read).1
    · simp
  · rintro rfl
    have half : (flatten fields).length / 2 = fields.length := by
      rw [flatten_length]
      omega
    have read := takePairs_complete fields []
    rw [List.append_nil] at read
    simp [readBindings, half, read]

private theorem other_word {tag : Bytes} {a b : String} (h : Keyword tag a)
    (different : ascii a ≠ ascii b) : ¬ Keyword tag b :=
  fun hb => different (h.symm.trans hb)

private theorem options_sound {args : List Bytes} {opts final : SetOptions} {rest : List Bytes}
    (h : readOptions opts args = .ok (final, rest)) : Options opts args final rest := by
  induction args generalizing opts with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Except.ok.inj h
    exact .nil
  | cons tag args ih =>
    rw [readOptions] at h
    split at h
    · rename_i fields
      obtain ⟨rfl, rfl⟩ := Except.ok.inj h
      exact .fields fields
    · split at h
      · rename_i fnx
        split at h
        · rename_i unset
          exact .fnx fnx unset (ih h)
        · cases h
      · split at h
        · rename_i fxx
          split at h
          · rename_i unset
            exact .fxx fxx unset (ih h)
          · cases h
        · split at h
          · rename_i ttl
            split at h
            · rename_i unset
              exact .keepTTL ttl unset (ih h)
            · cases h
          · split at h <;> cases h

private theorem options_complete {args : List Bytes} {opts final : SetOptions} {rest : List Bytes}
    (h : Options opts args final rest) : readOptions opts args = .ok (final, rest) := by
  induction h with
  | nil => rfl
  | fields tag => simp [readOptions, tag]
  | fnx tag unset _ ih =>
    simp [readOptions, other_word tag (by decide : ascii "FNX" ≠ ascii "FIELDS"), tag, unset, ih]
  | fxx tag unset _ ih =>
    simp [readOptions, other_word tag (by decide : ascii "FXX" ≠ ascii "FIELDS"),
      other_word tag (by decide : ascii "FXX" ≠ ascii "FNX"), tag, unset, ih]
  | keepTTL tag unset _ ih =>
    simp [readOptions, other_word tag (by decide : ascii "KEEPTTL" ≠ ascii "FIELDS"),
      other_word tag (by decide : ascii "KEEPTTL" ≠ ascii "FNX"),
      other_word tag (by decide : ascii "KEEPTTL" ≠ ascii "FXX"), tag, unset, ih]

private theorem bind_ok {α β : Type} {first : Except Error α} {next : α → Except Error β}
    {result : β} :
    (first >>= next) = .ok result ↔ ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [bind, Except.bind]

private theorem setFields_sound {args : List Bytes} {first : Field} {more : List Field} {rest : List Bytes}
    (h : readSetFields args = .ok (first, more, rest)) : SetFields args (first :: more) rest := by
  cases args with
  | nil => simp [readSetFields] at h
  | cons tag args =>
    cases args with
    | nil => simp [readSetFields] at h
    | cons word args =>
      by_cases fields : Keyword tag "FIELDS"
      · simp only [readSetFields, fields, ↓reduceIte, bind_ok] at h
        obtain ⟨count, hCount, hPairs⟩ := h
        split at hPairs
        · rename_i read
          obtain ⟨rfl, rfl, rfl⟩ := Except.ok.inj hPairs
          obtain ⟨rfl, rfl⟩ := takePairs_sound read
          exact .block fields ((readCount_iff ..).mp hCount)
        · cases hPairs
      · simp [readSetFields, fields] at h

private theorem setFields_complete {args : List Bytes} {first : Field} {more : List Field} {rest : List Bytes}
    (h : SetFields args (first :: more) rest) : readSetFields args = .ok (first, more, rest) := by
  cases h with
  | block fields count =>
    have read := takePairs_complete (first :: more) rest
    change takePairs (more.length + 1) (flatten (first :: more) ++ rest) =
      some (first :: more, rest) at read
    simp [readSetFields, fields, (readCount_iff ..).mpr count, read, bind, Except.bind]

private theorem setArgs_sound {args : List Bytes} {opts : SetOptions} {first : Field} {more : List Field}
    (h : readSetArgs args = .ok (opts, first, more)) : SetArgs args opts (first :: more) := by
  rw [readSetArgs, bind_ok] at h
  obtain ⟨⟨before, block⟩, hBefore, tail⟩ := h
  rw [bind_ok] at tail
  obtain ⟨⟨hd, tl, after⟩, hBlock, tail⟩ := tail
  rw [bind_ok] at tail
  obtain ⟨⟨final, rest⟩, hAfter, tail⟩ := tail
  by_cases empty : rest = []
  · subst rest
    have shape : (final, hd, tl) = (opts, first, more) := by
      simpa using tail
    obtain ⟨rfl, rfl, rfl⟩ := shape
    exact .fields (options_sound hBefore) (setFields_sound hBlock) (options_sound hAfter)
  · simp [empty] at tail

private theorem setArgs_complete {args : List Bytes} {opts : SetOptions} {first : Field} {more : List Field}
    (h : SetArgs args opts (first :: more)) : readSetArgs args = .ok (opts, first, more) := by
  cases h with
  | fields before block after =>
    simp [readSetArgs, options_complete before, setFields_complete block, options_complete after,
      bind, Except.bind]

private theorem getDel_sound {key tag word field : Bytes} {more : List Bytes} {request : Request}
    (h : readGetDel key tag word field more = .ok request) :
    Arguments .hgetdel (key :: tag :: word :: field :: more) request := by
  by_cases fields : Keyword tag "FIELDS"
  · simp only [readGetDel, fields, ↓reduceIte, bind_ok] at h
    obtain ⟨count, read, tail⟩ := h
    split at tail
    · rename_i length
      subst count
      obtain rfl := Except.ok.inj tail
      exact .hgetdel fields ((readCount_iff ..).mp read)
    · cases tail
  · simp [readGetDel, fields] at h

private theorem getEx_sound {key tag word field : Bytes} {more : List Bytes} {request : Request}
    (h : readGetEx key tag word field more = .ok request) :
    Arguments .hgetex (key :: tag :: word :: field :: more) request := by
  by_cases fields : CStringKeyword tag "FIELDS"
  · simp only [readGetEx, fields, ↓reduceIte, bind_ok] at h
    obtain ⟨count, read, tail⟩ := h
    split at tail
    · rename_i length
      subst count
      obtain rfl := Except.ok.inj tail
      exact .hgetex fields ((readCount_iff ..).mp read)
    · cases tail
  · simp [readGetEx, fields] at h

private theorem args_sound {name : Name} {args : List Bytes} {request : Request}
    (h : decodeArgs name args = .ok request) : Arguments name args request := by
  unfold decodeArgs at h
  split at h
  all_goals
    first
    | exact getDel_sound h
    | exact getEx_sound h
    | obtain rfl := Except.ok.inj h
      constructor
    | rw [bind_ok] at h
      obtain ⟨more, read, result⟩ := h
      obtain rfl := Except.ok.inj result
      obtain rfl := (readBindings_iff ..).mp read
      constructor
    | split at h
      · cases h
      · rename_i size
        rw [bind_ok] at h
        obtain ⟨⟨opts, first, more⟩, read, result⟩ := h
        obtain rfl := Except.ok.inj result
        exact .hsetex (by omega) (setArgs_sound read)
    | split at h
      · rename_i keyword
        obtain rfl := Except.ok.inj h
        exact .hrandfieldValues keyword
      · cases h
    | cases h

private theorem args_complete {name : Name} {args : List Bytes} {request : Request}
    (h : Arguments name args request) : decodeArgs name args = .ok request := by
  cases h with
  | hgetdel fields count =>
    simp [decodeArgs, readGetDel, fields, (readCount_iff ..).mpr count, bind, Except.bind]
  | hgetex fields count =>
    simp [decodeArgs, readGetEx, fields, (readCount_iff ..).mpr count, bind, Except.bind]
  | hsetex size setArgs =>
    simp [decodeArgs, size, setArgs_complete setArgs, bind, Except.bind, pure, Except.pure]
  | hrandfieldValues keyword => simp [decodeArgs, keyword]
  | _ => simp [decodeArgs, (readBindings_iff ..).mpr rfl, bind, Except.bind, pure, Except.pure]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => simp [decode]
    | cons word args =>
      rw [decode]
      split
      · simp
      · rename_i found
        exact fun h => .command ((name_iff ..).mp found) (args_sound h)
  · rintro ⟨name, args⟩
    simp [decode, (name_iff ..).mpr name, args_complete args]

theorem driveFrame_executed_iff (store : Data.Store) (id : Nat) (bytes rest : Bytes)
    (request : Request) (reply : Response) (next : Data.Store) :
    driveFrame store id bytes = (.ok (.executed ⟨id, request, reply⟩, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ Parses argv request ∧ bytes = wire ++ rest ∧
        step store request = (reply, next) := by
  constructor
  · unfold driveFrame
    split
    · simp
    · rename_i argv suffix read
      split
      · simp
      · rename_i command decoded
        intro driven
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := by
          simpa [Prod.mk.injEq, State.Op.mk.injEq] using driven
        obtain ⟨wire, frame, splitAt⟩ := (Wire.readFrame_iff ..).mp read
        exact ⟨wire, argv, frame, (decode_iff ..).mp decoded, splitAt, rfl⟩
  · rintro ⟨wire, argv, frame, parsed, splitAt, handled⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨wire, frame, splitAt⟩
    simp [driveFrame, read, (decode_iff ..).mpr parsed, handled]

theorem driveFrame_rejected_iff (store : Data.Store) (id : Nat) (bytes rest : Bytes)
    (reason : Error) (next : Data.Store) :
    driveFrame store id bytes = (.ok (.rejected reason, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ decode argv = .error reason ∧ bytes = wire ++ rest ∧
        next = store := by
  constructor
  · unfold driveFrame
    split
    · simp
    · rename_i argv suffix read
      split
      · rename_i error rejected
        intro h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by simpa [Prod.mk.injEq] using h
        obtain ⟨wire, frame, splitAt⟩ := (Wire.readFrame_iff ..).mp read
        exact ⟨wire, argv, frame, rejected, splitAt, rfl⟩
      · simp
  · rintro ⟨wire, argv, frame, rejected, splitAt, rfl⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨wire, frame, splitAt⟩
    simp [driveFrame, read, rejected]

end Silmaril.Proofs.Servers.Redis.HashArgv
