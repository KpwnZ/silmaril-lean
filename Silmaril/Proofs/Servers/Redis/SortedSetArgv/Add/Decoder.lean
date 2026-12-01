module

public import Silmaril.Servers.Redis.SortedSetArgv.Add.Defs
import Silmaril.Servers.Redis.SortedSetArgv.IntegerScore.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.SortedSetArgv.Add

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.SortedSetArgv
open Silmaril.Servers.Redis.SortedSetArgv.Add
open Data.SortedSets (AddOptions)

private theorem flag_iff (word : Bytes) (flag : Flag) :
    flag? word = some flag ↔ foldName word = flag.token := by
  constructor
  · intro h
    exact beq_iff_eq.mp (List.find?_some (p := fun f : Flag => foldName word == f.token) h)
  · intro h
    unfold flag?
    rw [h]
    cases flag <;> rfl

private theorem noFlag_iff (word : Bytes) :
    flag? word = none ↔ ∀ flag : Flag, foldName word ≠ flag.token := by
  constructor
  · intro h flag tokenMatch
    rw [(flag_iff word flag).mpr tokenMatch] at h
    contradiction
  · intro h
    cases found : flag? word with
    | none => rfl
    | some flag => exact (h flag ((flag_iff word flag).mp found)).elim

theorem scan_iff (options : AddOptions) (args : List Bytes) (final : AddOptions) (tail : List Bytes) :
    scan options args = (final, tail) ↔ Grammar.Options options args final tail := by
  constructor
  · induction args generalizing options with
    | nil => rintro ⟨⟩; exact .nil
    | cons word rest ih =>
      cases read : flag? word with
      | none =>
        intro h
        simp only [scan, read, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .stop ((noFlag_iff word).mp read)
      | some flag =>
        intro h
        exact .flag ((flag_iff word flag).mp read) (ih _ (by simpa only [scan, read] using h))
  · intro h
    induction h with
    | nil => rfl
    | stop none => simp only [scan, (noFlag_iff _).mpr none]
    | flag tokenMatch _ ih => simp only [scan, (flag_iff ..).mpr tokenMatch, ih]

private theorem tailLength {options final : AddOptions} {args tail : List Bytes}
    (h : Grammar.Options options args final tail) : tail.length ≤ args.length := by
  induction h with
  | nil | stop => exact Nat.le_refl _
  | flag _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)

private theorem pairWords_iff (args : List Bytes) (words : List (Bytes × Bytes)) :
    pairWords args = some words ↔ args = words.flatMap (fun (score, member) => [score, member]) := by
  induction args using pairWords.induct generalizing words with
  | case1 => cases words <;> simp [pairWords]
  | case2 score member rest ih =>
    cases words with
    | nil => simp [pairWords]
    | cons pair words =>
      obtain ⟨s, m⟩ := pair
      simp [pairWords, Option.map_eq_some_iff, ih, and_assoc, and_comm]
  | case3 score => cases words <;> simp [pairWords]

theorem readPairs_iff (index : Nat) (words : List (Bytes × Bytes)) (pairs : List (UInt64 × Bytes)) :
    readPairs index words = .ok pairs ↔ List.Forall₂ Grammar.Pair words pairs := by
  induction words generalizing index pairs with
  | nil => cases pairs <;> simp [readPairs]
  | cons pair words ih =>
    obtain ⟨score, member⟩ := pair
    cases pairs with
    | nil =>
      cases hs : IntegerScore.bits? score <;> cases hr : readPairs (index + 1) words <;>
        simp [readPairs, hs, hr, Option.elim, Bind.bind, Except.bind, Pure.pure, Except.pure]
    | cons pair pairs =>
      obtain ⟨bits, value⟩ := pair
      cases hs : IntegerScore.bits? score <;> cases hr : readPairs (index + 1) words <;>
        simp [readPairs, hs, hr, ← IntegerScore.bits_iff, ← ih (index + 1) pairs,
          Option.elim, Bind.bind, Except.bind, Pure.pure, Except.pure, Grammar.Pair, and_assoc]

private theorem decodeArgs_sound {args : List Bytes} {request : Data.SortedSets.Command}
    (h : decodeArgs args = .ok request) :
    ∃ key rest options words first more, args = key :: rest ∧ request = .zadd key options first more ∧
      Grammar.Options {} rest options (words.flatMap (fun (score, member) => [score, member])) ∧
      options.incr = false ∧ List.Forall₂ Grammar.Pair words (first :: more) := by
  unfold decodeArgs at h
  split at h
  · rename_i key word next rest
    -- Retain the equations for the lexical pass and for the shape and score checks.
    cases hs : scan {} (word :: next :: rest) with
    | mk opts args =>
      cases hp : pairWords args with
      | none => simp [hs, hp] at h
      | some words =>
        cases words with
        | nil => simp [hs, hp] at h
        | cons first more =>
          cases hi : opts.incr <;>
            cases hr : readPairs 0 (first :: more) <;>
            simp [hs, hp, hi, hr, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          case false.ok pairs =>
            cases pairs with
            | nil => simp at h
            | cons pair pairs =>
              simp at h
              subst request
              have shape := (pairWords_iff ..).mp hp
              exact ⟨_, _, opts, _, _, _, rfl, rfl, shape ▸ (scan_iff ..).mp hs, hi,
                (readPairs_iff ..).mp hr⟩
  · contradiction

private theorem decodeArgs_complete {args : List Bytes} {key : Key} {options : AddOptions}
    {words : List (Bytes × Bytes)} {first : UInt64 × Bytes} {more : List (UInt64 × Bytes)}
    (optionsParsed : Grammar.Options {} args options (words.flatMap (fun (score, member) => [score, member])))
    (noIncrement : options.incr = false) (pairs : List.Forall₂ Grammar.Pair words (first :: more)) :
    decodeArgs (key :: args) = .ok (.zadd key options first more) := by
  cases words with
  | nil => cases pairs
  | cons head tail =>
    obtain ⟨score, member⟩ := head
    have length := tailLength optionsParsed
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at length
    cases args with
    | nil => simp at length
    | cons word rest =>
      cases rest with
      | nil => simp at length
      | cons next rest =>
        have shape := (pairWords_iff _ ((score, member) :: tail)).mpr rfl
        have read := (readPairs_iff 0 ..).mpr pairs
        simp only [decodeArgs, (scan_iff ..).mpr optionsParsed, shape, noIncrement, Bool.false_eq_true,
          ↓reduceIte, Bind.bind, Except.bind, read, Pure.pure, Except.pure]

theorem decode_iff (argv : List Bytes) (request : Data.SortedSets.Command) :
    decode argv = some (.ok request) ↔ Parses argv request := by
  constructor
  · cases argv with
    | nil => intro h; cases h
    | cons word args =>
      by_cases matched : foldName word = token
      · intro h
        obtain ⟨key, rest, _, _, _, _, rfl, rfl, opts, noIncr, pairs⟩ :=
          decodeArgs_sound (by simpa [decode, matched] using h)
        exact .zadd matched opts noIncr pairs
      · simp [decode, matched]
  · rintro ⟨matched, opts, noIncr, pairs⟩
    simp [decode, matched, decodeArgs_complete opts noIncr pairs]

end Silmaril.Proofs.Servers.Redis.SortedSetArgv.Add
