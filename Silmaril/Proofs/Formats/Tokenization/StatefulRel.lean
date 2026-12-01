module

public import Silmaril.Formats.Tokenization.StatefulRel
public import Silmaril.Proofs.Formats.Tokenization.Stateful

public section

namespace Silmaril.Proofs.Formats.Tokenization

open Silmaril.Formats.Tokenization

universe u

-- ─── Helper: cons expansion for tokenListUpdate ──────────────────────────────

private theorem tokenListUpdate_cons_char {σ Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8))
    (update : Token → σ → σ)
    (t : Token) (ts : List Token) (s : σ) (input : List UInt8)
    (ts' : List Token) (rest : List UInt8) (s'' : σ) :
    (t :: ts', rest, s'') ∈ StateParser.tokenListUpdate consume update (t :: ts) s input ↔
      ∃ mid : List UInt8,
        consume t input = some mid ∧
        (ts', rest, s'') ∈ StateParser.tokenListUpdate consume update ts (update t s) mid := by
  rw [Proofs.Formats.Tokenization.StateParser.tokenListUpdate_cons]
  cases hc : consume t input with
  | none =>
    have hnil : StateParser.tokenOfConsumeUpdate consume update t s input = [] := by
      simp [StateParser.tokenOfConsumeUpdate, hc]
    simp [hnil]
  | some mid =>
    have hone : StateParser.tokenOfConsumeUpdate consume update t s input =
        [(t, mid, update t s)] := by
      simp [StateParser.tokenOfConsumeUpdate, hc]
    rw [hone, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map]
    constructor
    · rintro ⟨⟨tl, r', send⟩, hmem, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨htl, rfl, rfl⟩ := heq
      simp only [List.cons.injEq] at htl
      exact ⟨mid, rfl, htl.2 ▸ hmem⟩
    · rintro ⟨mid', h_mid, hmem⟩
      have hmid : mid = mid' := Option.some.inj h_mid
      subst hmid
      exact ⟨(ts', rest, s''), hmem, rfl⟩

-- ─── Helper: cons expansion for tokenList (passthrough) ──────────────────────

private theorem tokenList_cons_char {σ Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8))
    (s : σ) (t : Token) (ts : List Token) (input : List UInt8)
    (ts' : List Token) (rest : List UInt8) (s'' : σ) :
    (t :: ts', rest, s'') ∈ StateParser.tokenList consume (t :: ts) s input ↔
      ∃ mid : List UInt8,
        consume t input = some mid ∧
        (ts', rest, s'') ∈ StateParser.tokenList consume ts s mid := by
  rw [StateParser.tokenList_cons]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨⟨m, r, smid⟩, hmatch, hmem_tail⟩
    change StateParser.StateRel (StateParser.tokenOfConsume consume t) s input m r smid at hmatch
    rw [StateParser.mem_tokenOfConsume] at hmatch
    obtain ⟨rfl, hc, rfl⟩ := hmatch
    rw [List.mem_map] at hmem_tail
    obtain ⟨⟨tl, r', send⟩, hmem2, heq⟩ := hmem_tail
    simp only [Prod.mk.injEq] at heq
    obtain ⟨htl, rfl, rfl⟩ := heq
    simp only [List.cons.injEq] at htl
    exact ⟨r, hc, htl.2 ▸ hmem2⟩
  · rintro ⟨mid, hc, hmem⟩
    refine ⟨(t, mid, s), ?_, ?_⟩
    · change StateParser.StateRel (StateParser.tokenOfConsume consume t) s input t mid s
      rw [StateParser.mem_tokenOfConsume]
      exact ⟨rfl, hc, rfl⟩
    · rw [List.mem_map]
      exact ⟨(ts', rest, s''), hmem, rfl⟩

-- ─── Main theorem: TokenListRel ↔ tokenListUpdate membership ─────────────────

theorem tokenListRel_iff_mem_tokenListUpdate {σ Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8))
    (update : Token → σ → σ)
    {s : σ} {input : List UInt8} {ts : List Token} {rest : List UInt8} {s' : σ} :
    TokenListRel (stateConsumeRel consume update) s input ts rest s' ↔
      (ts, rest, s') ∈ StateParser.tokenListUpdate consume update ts s input := by
  induction ts generalizing s input with
  | nil =>
    constructor
    · intro h
      cases h with
      | nil => exact List.mem_singleton.mpr rfl
    · intro h
      change ([], rest, s') ∈ [([], input, s)] at h
      rw [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact TokenListRel.nil _ _
  | cons t ts ih =>
    rw [tokenListUpdate_cons_char]
    constructor
    · intro h
      cases h with
      | cons =>
        rename_i smid mid h1 h2
        obtain ⟨hc, rfl⟩ := h1
        exact ⟨mid, hc, ih.mp h2⟩
    · rintro ⟨mid, hc, hmem⟩
      exact TokenListRel.cons _ _ _ _ _ _ _ _
        ⟨hc, rfl⟩ (ih.mpr hmem)

-- ─── Passthrough version: parserConsumeRel ↔ tokenList membership ────────────

theorem tokenListRel_iff_mem_tokenList {σ Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8))
    {s : σ} {input : List UInt8} {ts : List Token} {rest : List UInt8} {s' : σ} :
    TokenListRel (parserConsumeRel consume) s input ts rest s' ↔
      (ts, rest, s') ∈ StateParser.tokenList consume ts s input := by
  induction ts generalizing s input with
  | nil =>
    simp only [StateParser.tokenList_nil]
    constructor
    · intro h
      cases h with
      | nil => exact List.mem_singleton.mpr rfl
    · intro h
      change ([], rest, s') ∈ [([], input, s)] at h
      rw [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact TokenListRel.nil _ _
  | cons t ts ih =>
    rw [tokenList_cons_char]
    constructor
    · intro h
      cases h with
      | cons =>
        rename_i smid mid h1 h2
        obtain ⟨hc, rfl⟩ := h1
        exact ⟨mid, hc, ih.mp h2⟩
    · rintro ⟨mid, hc, hmem⟩
      exact TokenListRel.cons _ _ _ _ _ _ _ _
        ⟨hc, rfl⟩ (ih.mpr hmem)

-- ─── Prop erasure theorems ────────────────────────────────────────────────────

theorem tokenListMem_iff {Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8))
    {ts : List Token} {input rest : List UInt8} :
    tokenListMem consume ts input rest ↔
      ∃ ts' : List Token, (ts', rest) ∈ Parser.tokenList consume ts input :=
  Iff.rfl

theorem tokenListMem_complete {Token : Type u}
    {R : Family Token} {consume : Token → List UInt8 → Option (List UInt8)}
    (hc : Complete R consume) {ts : List Token} {input rest : List UInt8} :
    Postfix (lift R ts) input rest → tokenListMem consume ts input rest :=
  Proofs.Formats.Tokenization.Parser.tokenList_complete hc

theorem tokenListMem_sound {Token : Type u}
    {R : Family Token} {consume : Token → List UInt8 → Option (List UInt8)}
    (hs : Sound R consume) {ts : List Token} {input rest : List UInt8} :
    tokenListMem consume ts input rest → Postfix (lift R ts) input rest := by
  rintro ⟨ts', h⟩
  exact Proofs.Formats.Tokenization.Parser.tokenList_sound hs h

end Silmaril.Proofs.Formats.Tokenization
