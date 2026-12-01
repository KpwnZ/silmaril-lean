module

public import Silmaril.Formats.Delimited.Defs
import Silmaril.Prelude.Bytes.Thms

/-! Proofs for `Silmaril.Formats.Delimited.Thms`. -/

public section

namespace Silmaril.Formats.Delimited.Proofs

open Silmaril.Formats.Delimited Silmaril.Formats.Delimited.Internal

theorem feed_append (cfg : Config) (s : State) (a b : List UInt8) :
    feed cfg s (a ++ b) = (feed cfg s a).bind fun p =>
      (feed cfg p.1 b).map fun q => (q.1, p.2 ++ q.2) := by
  induction a generalizing s with
  | nil => cases h : feed cfg s b <;> simp [feed, h, Except.bind, Except.map]
  | cons x xs ih =>
    simp only [List.cons_append, feed, ih]
    cases step cfg s x with
    | error => rfl
    | ok p =>
      obtain ⟨s₁, r⟩ := p
      simp only [bind, Except.bind]
      cases feed cfg s₁ xs with
      | error => rfl
      | ok q =>
        obtain ⟨s₂, rs₁⟩ := q
        cases h : feed cfg s₂ b <;> simp [h, Except.map, pure, Except.pure, List.append_assoc]

theorem feedKBytes_eq (cfg : Config) (s : State) (t : KBytes) :
    feedKBytes cfg s t = feed cfg s t.toList := by
  induction t generalizing s with
  | leaf n v => rfl
  | node n l r ihl ihr =>
    simp only [feedKBytes, KBytes.toList, feed_append, ihl, ihr]
    cases feed cfg s l.toList with
    | error => rfl
    | ok p => cases feed cfg p.1 r.toList <;> rfl

theorem parse_append (cfg : Config) (a b : List UInt8) :
    parse cfg (a ++ b) = (feed cfg .init a).bind fun p =>
      (feed cfg p.1 b).bind fun q =>
        (finish cfg q.1).map fun last => p.2 ++ q.2 ++ last.toList := by
  simp only [parse, feed_append]
  cases feed cfg .init a with
  | error => rfl
  | ok p =>
    cases h₂ : feed cfg p.1 b with
    | error => simp [h₂, bind, Except.bind, Except.map]
    | ok q =>
      cases h₃ : finish cfg q.1 <;>
        simp [h₂, h₃, bind, Except.bind, Except.map, pure, Except.pure]

theorem parseKLBytes_eq (cfg : Config) (t : KLBytes) :
    parseKLBytes cfg t = parse cfg t.toBytes.toList := by
  simp only [parseKLBytes, parse, feedKBytes_eq]

theorem push_spec {cfg : Config} {s s' : State} {b : UInt8} {m : Mode}
    (h : push cfg s b m = .ok s') (hb : State.Bounded cfg s) :
    State.Bounded cfg s' ∧ s'.offset = s.offset + 1 := by
  unfold push at h
  split at h
  · rename_i hlt
    cases h; obtain ⟨h1, -, h3, h4⟩ := hb
    exact ⟨⟨by simp [h1], by simp; omega, h3, h4⟩, rfl⟩
  · cases h

theorem addField_spec {cfg : Config} {s s' : State} (h : addField cfg s = .ok s')
    (hb : State.Bounded cfg s) :
    s'.fieldLen = 0 ∧ s'.field = [] ∧ s'.fields.length = s'.fieldCount ∧
      s'.fieldCount ≤ cfg.maxFields ∧ s'.offset = s.offset := by
  unfold addField at h
  split at h
  · rename_i hlt
    cases h; obtain ⟨-, -, h3, -⟩ := hb
    exact ⟨rfl, rfl, by simp [h3], by simp; omega, rfl⟩
  · cases h

theorem endRecord_spec {cfg : Config} {s s' : State} {e : Ending} {r : Record}
    (h : endRecord cfg s e = .ok (s', r)) (hb : State.Bounded cfg s) :
    State.Bounded cfg s' ∧ s'.offset = s.offset + 1 := by
  unfold endRecord at h
  cases ha : addField cfg s with
  | error => simp [ha, bind, Except.bind] at h
  | ok s₁ =>
    obtain ⟨-, -, -, -, ho⟩ := addField_spec ha hb
    simp only [ha, bind, Except.bind] at h
    split at h <;> (try split at h) <;>
      first
      | (cases h; exact ⟨⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _⟩, by simp [nextRecord, ho]⟩)
      | cases h

theorem step_spec {cfg : Config} {s s' : State} {b : UInt8} {r : Option Record}
    (h : step cfg s b = .ok (s', r)) (hb : State.Bounded cfg s) :
    State.Bounded cfg s' ∧ s'.offset = s.offset + 1 := by
  have hData : ∀ {m}, data cfg s b m = .ok (s', r) → State.Bounded cfg s' ∧ s'.offset = s.offset + 1 := by
    intro m hd
    unfold data at hd
    cases hp : push cfg s b m with
    | error => simp [hp, bind, Except.bind] at hd
    | ok s₁ =>
      simp only [hp, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hd
      obtain ⟨rfl, -⟩ := hd
      exact push_spec hp hb
  have hDelim : delimit cfg s = .ok (s', r) → State.Bounded cfg s' ∧ s'.offset = s.offset + 1 := by
    intro hd
    unfold delimit at hd
    split at hd
    case isFalse => cases hd
    cases ha : addField cfg s with
    | error => simp [ha, bind, Except.bind] at hd
    | ok s₁ =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := addField_spec ha hb
      simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hd
      obtain ⟨rfl, -⟩ := hd
      exact ⟨⟨by simp [h1, h2], by simp [h1], h3, h4⟩, by simp [h5]⟩
  have hLine : ∀ {bl e}, endLine cfg s bl e = .ok (s', r) →
      State.Bounded cfg s' ∧ s'.offset = s.offset + 1 := by
    intro bl e hd
    unfold endLine at hd
    split at hd
    · cases hd; exact ⟨⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _⟩, rfl⟩
    · cases he : endRecord cfg s e with
      | error => simp [he, bind, Except.bind] at hd
      | ok p =>
        obtain ⟨s₁, r₁⟩ := p
        simp only [he, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hd
        obtain ⟨rfl, -⟩ := hd
        exact endRecord_spec he hb
  have hCR : ∀ {bl}, toCR s bl = .ok (s', r) → State.Bounded cfg s' ∧ s'.offset = s.offset + 1 := by
    intro bl hd
    cases hd; exact ⟨hb, rfl⟩
  unfold step at h
  split at h <;> (repeat' split at h) <;>
    first
    | exact hDelim h
    | exact hLine h
    | exact hCR h
    | exact hData h
    | (cases h; exact ⟨hb, rfl⟩)
    | cases h

theorem feed_spec {cfg : Config} {s s' : State} {bs : List UInt8} {rs : List Record}
    (h : feed cfg s bs = .ok (s', rs)) (hb : State.Bounded cfg s) :
    State.Bounded cfg s' ∧ s'.offset = s.offset + bs.length := by
  induction bs generalizing s rs with
  | nil => cases h; exact ⟨hb, rfl⟩
  | cons x xs ih =>
    simp only [feed] at h
    cases hs : step cfg s x with
    | error => simp [hs, bind, Except.bind] at h
    | ok p =>
      obtain ⟨s₁, r⟩ := p
      obtain ⟨hb₁, ho₁⟩ := step_spec hs hb
      simp only [hs, bind, Except.bind] at h
      cases hf : feed cfg s₁ xs with
      | error => simp [hf] at h
      | ok q =>
        obtain ⟨s₂, rs₂⟩ := q
        simp only [hf, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        obtain ⟨hb₂, ho₂⟩ := ih hf hb₁
        exact ⟨hb₂, by simp [ho₂, ho₁]; omega⟩

theorem init_bounded (cfg : Config) : State.Bounded cfg .init :=
  ⟨rfl, Nat.zero_le _, rfl, Nat.zero_le _⟩

end Silmaril.Formats.Delimited.Proofs
