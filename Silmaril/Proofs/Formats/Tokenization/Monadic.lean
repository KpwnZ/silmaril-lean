module

public import Silmaril.Formats.Tokenization.Monadic
public import Silmaril.Formats.Tokenization.Thms

public section

namespace Silmaril.Proofs.Formats.Tokenization

open Silmaril.Formats.Tokenization

universe u v

-- ─── Helper lemmas ────────────────────────────────────────────────────────────

/-- List flatMap is associative. -/
private theorem list_flatMap_flatMap {α β γ : Type u} (l : List α)
    (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => simp
  | cons h tl ih => simp [List.flatMap_cons, List.flatMap_append, ih]

/-- `l.flatMap (fun x => [f x]) = l.map f`. -/
private theorem list_flatMap_singleton {α β : Type u} (l : List α) (f : α → β) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => simp
  | cons h tl ih => simp [List.flatMap_cons, ih]

-- ─── Helper: tokenList on [] reduces to a singleton ──────────────────────────

private theorem tokenList_nil_eq {Token : Type v}
    (consume : Token → List UInt8 → Option (List UInt8)) (input : List UInt8) :
    Parser.tokenList consume ([] : List Token) input = [([], input)] := rfl

-- ─── LawfulMonad proofs for Parser ────────────────────────────────────────────

namespace Parser

variable {α β γ : Type u}

/-- Left identity: mapping `id` through the monad leaves results unchanged. -/
theorem id_map (p : Silmaril.Formats.Tokenization.Parser α) : id <$> p = p := by
  funext input
  show Parser.bind p (fun a => Parser.pure (id a)) input = p input
  simp [Parser.bind, Parser.pure, id]

/-- Right identity: binding with `pure` returns the same parser. -/
theorem pure_bind (a : α) (f : α → Silmaril.Formats.Tokenization.Parser β) :
    pure a >>= f = f a := by
  funext input
  show Parser.bind (Parser.pure a) f input = f a input
  simp [Parser.bind, Parser.pure]

/-- Associativity of sequential composition. -/
theorem bind_assoc
    (p : Silmaril.Formats.Tokenization.Parser α)
    (f : α → Silmaril.Formats.Tokenization.Parser β)
    (g : β → Silmaril.Formats.Tokenization.Parser γ) :
    p >>= f >>= g = p >>= fun a => f a >>= g := by
  funext input
  show Parser.bind (Parser.bind p f) g input =
       Parser.bind p (fun a => Parser.bind (f a) g) input
  simp only [Parser.bind]
  exact list_flatMap_flatMap (p input) _ _

-- ─── `literal` ────────────────────────────────────────────────────────────────

theorem literal_mem_iff {spelling input rest : List UInt8} :
    (spelling, rest) ∈ Parser.literal spelling input ↔ input = spelling ++ rest := by
  simp only [Parser.literal]
  by_cases h : spelling <+: input
  · rw [ite_eq_left (List.isPrefixOf_iff_prefix.mpr h)]
    simp only [List.mem_singleton, Prod.mk.injEq, true_and]
    have ht := List.prefix_iff_eq_take.mp h
    have he : spelling ++ input.drop spelling.length = input :=
      (congrArg (· ++ input.drop spelling.length) ht).trans (List.take_append_drop ..)
    exact ⟨fun hr => he.symm.trans (congrArg (spelling ++ ·) hr.symm),
           fun hr => (List.append_cancel_left (he.trans hr)).symm⟩
  · have hf : spelling.isPrefixOf input = false :=
      Bool.eq_false_iff.mpr (fun ht => h (List.isPrefixOf_iff_prefix.mp ht))
    rw [ite_eq_right (by simp [hf])]
    simp only [List.not_mem_nil, false_iff]
    exact fun he => h ⟨rest, he.symm⟩

-- ─── Relational erasure for `tokenOfConsume` ──────────────────────────────────

theorem mem_tokenOfConsume_iff {Token : Type v}
    (consume : Token → List UInt8 → Option (List UInt8))
    {t t' : Token} {input rest : List UInt8} :
    (t', rest) ∈ Parser.tokenOfConsume consume t input ↔
      t' = t ∧ consume t input = some rest := by
  simp only [Parser.tokenOfConsume]
  cases h : consume t input with
  | none =>
    simp [Option.map, Option.toList, List.not_mem_nil]
  | some r =>
    simp only [Option.map, Option.toList, List.mem_singleton, Prod.mk.injEq, Option.some.injEq]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, b.symm⟩
    · rintro ⟨a, b⟩; exact ⟨a, b.symm⟩

theorem tokenOfConsume_sound {Token : Type v} {R : Family Token}
    {consume : Token → List UInt8 → Option (List UInt8)}
    (hs : Sound R consume) {t : Token} {input rest : List UInt8} :
    (t, rest) ∈ Parser.tokenOfConsume consume t input → Postfix (R t) input rest := by
  rw [mem_tokenOfConsume_iff]
  rintro ⟨_, h⟩
  exact hs h

theorem tokenOfConsume_complete {Token : Type v} {R : Family Token}
    {consume : Token → List UInt8 → Option (List UInt8)}
    (hc : Complete R consume) {t : Token} {input rest : List UInt8} :
    Postfix (R t) input rest →
      (t, rest) ∈ Parser.tokenOfConsume consume t input := by
  intro hp
  rw [mem_tokenOfConsume_iff]
  exact ⟨rfl, hc hp⟩

-- ─── Sequential composition laws for `tokenList` ─────────────────────────────

theorem tokenList_cons {Token : Type v} (t : Token) (ts : List Token)
    (consume : Token → List UInt8 → Option (List UInt8)) (input : List UInt8) :
    Parser.tokenList consume (t :: ts) input =
      (Parser.tokenOfConsume consume t input).flatMap fun (matched, rest) =>
        (Parser.tokenList consume ts rest).map fun (tail, rest') =>
          (matched :: tail, rest') := by
  simp only [Parser.tokenList, bind, Parser.bind, pure, Parser.pure]
  congr 1
  funext ⟨matched, rest⟩
  exact list_flatMap_singleton _ _

theorem tokenList_append {Token : Type v}
    (consume : Token → List UInt8 → Option (List UInt8)) (ts₁ ts₂ : List Token)
    (input : List UInt8) :
    Parser.tokenList consume (ts₁ ++ ts₂) input =
      (Parser.tokenList consume ts₁ input).flatMap fun pair =>
        (Parser.tokenList consume ts₂ pair.2).map fun pair2 =>
          (pair.1 ++ pair2.1, pair2.2) := by
  induction ts₁ generalizing input with
  | nil =>
    rw [tokenList_nil_eq]
    simp [List.nil_append, Prod.eta]
  | cons t ts ih =>
    rw [List.cons_append, tokenList_cons, tokenList_cons]
    -- Reshape RHS: (A.flatMap f).flatMap g  →  A.flatMap (fun x => (f x).flatMap g)
    rw [list_flatMap_flatMap]
    -- Now both sides are A.flatMap (fun (m,r) => ...)
    congr 1
    funext ⟨m, r⟩
    -- funext introduces a match; use simp only (with iota) to reduce it and apply ih
    -- LHS: (tl (ts++ts₂) r).map fm    RHS: ((tl ts r).map fm).flatMap g
    simp only [ih, List.map_flatMap, List.flatMap_map]
    -- Now both sides are (tl ts r).flatMap (fun pair => ...)
    congr 1
    funext ⟨r₁, mid⟩
    -- collapse double map on LHS, then congr closes by definitional eq (cons_append is rfl)
    rw [List.map_map]
    congr 1

theorem tokenList_fst {Token : Type v}
    {consume : Token → List UInt8 → Option (List UInt8)} {ts : List Token}
    {input : List UInt8} {ts' : List Token} {rest : List UInt8} :
    (ts', rest) ∈ Parser.tokenList consume ts input → ts' = ts := by
  induction ts generalizing input ts' rest with
  | nil =>
    rw [tokenList_nil_eq]
    intro h
    rw [List.mem_singleton, Prod.mk.injEq] at h
    exact h.1
  | cons t ts ih =>
    rw [tokenList_cons]
    simp only [List.mem_flatMap, List.mem_map]
    rintro ⟨⟨matched, r⟩, hmatch, ⟨⟨tail, r'⟩, htail, hpair⟩⟩
    have hpair' := Prod.mk.inj hpair
    rw [← hpair'.1]
    rw [mem_tokenOfConsume_iff] at hmatch
    rw [hmatch.1, ih htail]

theorem tokenList_sound {Token : Type v} {R : Family Token}
    {consume : Token → List UInt8 → Option (List UInt8)}
    (hs : Sound R consume) {ts : List Token}
    {input : List UInt8} {ts' : List Token} {rest : List UInt8} :
    (ts', rest) ∈ Parser.tokenList consume ts input → Postfix (lift R ts) input rest := by
  induction ts generalizing input ts' rest with
  | nil =>
    rw [tokenList_nil_eq]
    intro h
    rw [List.mem_singleton, Prod.mk.injEq] at h
    rw [postfix_lift_nil]
    exact h.2.symm
  | cons t ts ih =>
    rw [tokenList_cons]
    simp only [List.mem_flatMap, List.mem_map]
    rintro ⟨⟨matched, rest'⟩, hmatch, ⟨⟨tail, rest''⟩, htail, h⟩⟩
    have hpair := Prod.mk.inj h
    rw [postfix_lift_cons]
    rw [mem_tokenOfConsume_iff] at hmatch
    obtain ⟨rfl, hsome⟩ := hmatch
    exact ⟨rest', hs hsome, hpair.2 ▸ ih htail⟩

theorem tokenList_complete {Token : Type v} {R : Family Token}
    {consume : Token → List UInt8 → Option (List UInt8)}
    (hc : Complete R consume) {ts : List Token}
    {input rest : List UInt8} :
    Postfix (lift R ts) input rest →
      ∃ ts' : List Token, (ts', rest) ∈ Parser.tokenList consume ts input := by
  induction ts generalizing input with
  | nil =>
    intro hpost
    rw [postfix_lift_nil] at hpost
    exact ⟨[], by rw [tokenList_nil_eq]; exact List.mem_singleton.mpr (Prod.ext rfl hpost.symm)⟩
  | cons t ts ih =>
    rw [postfix_lift_cons]
    rintro ⟨middle, hpost_t, hpost_ts⟩
    have hsome : consume t input = some middle := hc hpost_t
    obtain ⟨ts', hmem⟩ := ih hpost_ts
    refine ⟨t :: ts', ?_⟩
    rw [tokenList_cons]
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨(t, middle), by rw [mem_tokenOfConsume_iff]; exact ⟨rfl, hsome⟩,
           (ts', rest), hmem, rfl⟩

end Parser

end Silmaril.Proofs.Formats.Tokenization
