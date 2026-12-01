module

public import Silmaril.Formats.Tokenization.Stateful
public import Silmaril.Proofs.Formats.Tokenization.Monadic

public section

namespace Silmaril.Proofs.Formats.Tokenization

open Silmaril.Formats.Tokenization

universe u

-- ─── Helper lemmas ────────────────────────────────────────────────────────────

private theorem list_flatMap_flatMap {α β γ : Type u} (l : List α)
    (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => simp
  | cons h tl ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private theorem list_flatMap_singleton {α β : Type u} (l : List α) (f : α → β) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => simp
  | cons h tl ih => simp [List.flatMap_cons, ih]

-- ─── LawfulMonad proofs for StateParser σ ────────────────────────────────────

namespace StateParser

variable {σ α β γ : Type u}

theorem id_map (p : StateParser σ α) : id <$> p = p := by
  funext s input
  simp only [Functor.map, Function.comp, StateParser.bind, StateParser.pure, id]
  exact list_flatMap_singleton (p s input) id |>.trans (List.map_id _)

theorem pure_bind (a : α) (f : α → StateParser σ β) :
    pure a >>= f = f a := by
  funext s input
  simp [bind, StateParser.bind, pure, StateParser.pure]

theorem bind_assoc (p : StateParser σ α) (f : α → StateParser σ β)
    (g : β → StateParser σ γ) :
    p >>= f >>= g = p >>= fun a => f a >>= g := by
  funext s input
  simp only [bind, StateParser.bind]
  exact list_flatMap_flatMap (p s input) _ _

-- ─── `ofParser` state threading ───────────────────────────────────────────────

theorem stateRel_ofParser {Token : Type u} (p : Parser Token)
    (s s' : σ) (input : List UInt8) (t : Token) (rest : List UInt8) :
    StateParser.StateRel (StateParser.ofParser p) s input t rest s' ↔
      (t, rest) ∈ p input ∧ s' = s := by
  simp only [StateParser.StateRel, StateParser.ofParser, List.mem_map]
  constructor
  · rintro ⟨⟨a, r⟩, hmem, rfl, rfl, rfl⟩
    exact ⟨hmem, rfl⟩
  · rintro ⟨hmem, rfl⟩
    exact ⟨(t, rest), hmem, rfl⟩

-- ─── State membership lemmas ──────────────────────────────────────────────────

theorem mem_tokenOfConsume {Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8))
    {t t' : Token} {s s' : σ} {input rest : List UInt8} :
    StateParser.StateRel (StateParser.tokenOfConsume consume t) s input t' rest s' ↔
      t' = t ∧ consume t input = some rest ∧ s' = s := by
  -- Unfold tokenOfConsume first so StateRel wraps ofParser, then apply stateRel_ofParser
  simp only [StateParser.tokenOfConsume]
  rw [stateRel_ofParser,
      Silmaril.Proofs.Formats.Tokenization.Parser.mem_tokenOfConsume_iff]
  -- Goal: (t' = t ∧ consume t input = some rest) ∧ s' = s ↔ t' = t ∧ consume t input = some rest ∧ s' = s
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem mem_tokenOfConsumeUpdate {Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8))
    (update : Token → σ → σ)
    {t t' : Token} {s s' : σ} {input rest : List UInt8} :
    StateParser.StateRel
      (StateParser.tokenOfConsumeUpdate consume update t) s input t' rest s' ↔
      t' = t ∧ consume t input = some rest ∧ s' = update t s := by
  simp only [StateParser.StateRel, StateParser.tokenOfConsumeUpdate, Option.toList, Option.map]
  cases h : consume t input with
  | none => simp [List.not_mem_nil]
  | some r =>
    simp only [List.mem_singleton, Prod.mk.injEq]
    constructor
    · -- LHS: t' = t ∧ rest = r ∧ s' = update t s
      -- RHS: t' = t ∧ some r = some rest ∧ s' = update t s  (consume t input ↦ some r)
      rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, hsome, rfl⟩
      -- hsome : some r = some rest  (since consume t input ↦ some r)
      have : r = rest := Option.some.inj hsome
      exact ⟨rfl, this.symm, rfl⟩

-- ─── Key lemma: StateParser.tokenList = ofParser lifted ───────────────────────

/-- `StateParser.tokenList` with pure consumers exactly lifts `Parser.tokenList`:
each result carries the initial state through unchanged. -/
private theorem tokenList_lift {Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8)) (ts : List Token)
    (s : σ) (input : List UInt8) :
    StateParser.tokenList consume ts s input =
      (Silmaril.Formats.Tokenization.Parser.tokenList consume ts input).map
        fun (ts', rest) => (ts', rest, s) := by
  induction ts generalizing s input with
  | nil =>
    simp [StateParser.tokenList, Silmaril.Formats.Tokenization.Parser.tokenList,
          pure, StateParser.pure, Silmaril.Formats.Tokenization.Parser.pure]
  | cons t ts ih =>
    -- Unfold LHS using tokenList definition
    have lhs_step : StateParser.tokenList consume (t :: ts) s input =
        (StateParser.tokenOfConsume consume t s input).flatMap fun (m, r, s') =>
          (StateParser.tokenList consume ts s' r).map fun (tail, r', s'') =>
            (m :: tail, r', s'') := by
      simp only [StateParser.tokenList, bind, StateParser.bind, pure, StateParser.pure]
      congr 1; funext ⟨m, r, s'⟩; exact list_flatMap_singleton _ _
    -- Unfold RHS using Parser.tokenList
    have rhs_step :
        (Silmaril.Formats.Tokenization.Parser.tokenList consume (t :: ts) input).map
          (fun (ts', rest) => (ts', rest, s)) =
        ((Silmaril.Formats.Tokenization.Parser.tokenOfConsume consume t input).flatMap
          fun (m, r) =>
            (Silmaril.Formats.Tokenization.Parser.tokenList consume ts r).map
              fun (tail, r') => (m :: tail, r')).map
          (fun (ts', rest) => (ts', rest, s)) := by
      congr 1
      exact Silmaril.Proofs.Formats.Tokenization.Parser.tokenList_cons t ts consume input
    rw [lhs_step, rhs_step]
    -- Unfold tokenOfConsume via ofParser
    simp only [StateParser.tokenOfConsume, StateParser.ofParser]
    -- (Parser.tokenOfConsume consume t input).map (fun (t', r) => (t', r, s)) is the LHS token consumer
    rw [List.flatMap_map, List.map_flatMap]
    congr 1
    funext ⟨m, r⟩
    -- Now apply ih with s' = s (since ofParser threads state unchanged)
    rw [ih]
    simp [List.map_map]

-- ─── Sequential composition laws ─────────────────────────────────────────────

theorem tokenList_cons {Token : Type u} (t : Token) (ts : List Token)
    (consume : Token → List UInt8 → Option (List UInt8)) (s : σ) (input : List UInt8) :
    StateParser.tokenList consume (t :: ts) s input =
      (StateParser.tokenOfConsume consume t s input).flatMap fun (matched, rest, s') =>
        (StateParser.tokenList consume ts s' rest).map fun (tail, rest', s'') =>
          (matched :: tail, rest', s'') := by
  simp only [StateParser.tokenList, bind, StateParser.bind, pure, StateParser.pure]
  congr 1
  funext ⟨matched, rest, s'⟩
  exact list_flatMap_singleton _ _

theorem tokenList_append {Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8)) (ts₁ ts₂ : List Token)
    (s : σ) (input : List UInt8) :
    StateParser.tokenList consume (ts₁ ++ ts₂) s input =
      (StateParser.tokenList consume ts₁ s input).flatMap fun (r₁, mid, s') =>
        (StateParser.tokenList consume ts₂ s' mid).map fun (r₂, rest, s'') =>
          (r₁ ++ r₂, rest, s'') := by
  simp only [tokenList_lift,
             Silmaril.Proofs.Formats.Tokenization.Parser.tokenList_append]
  rw [List.map_flatMap, List.flatMap_map]
  congr 1
  funext ⟨r₁, mid⟩
  simp [List.map_map]

theorem tokenList_fst {Token : Type u}
    {consume : Token → List UInt8 → Option (List UInt8)} {ts : List Token}
    {s : σ} {input : List UInt8} {ts' : List Token} {rest : List UInt8} {s' : σ} :
    (ts', rest, s') ∈ StateParser.tokenList consume ts s input → ts' = ts := by
  rw [tokenList_lift]
  simp only [List.mem_map]
  rintro ⟨⟨ts'', rest''⟩, hmem, rfl, rfl, rfl⟩
  exact Silmaril.Proofs.Formats.Tokenization.Parser.tokenList_fst hmem

theorem tokenList_state_passthrough {Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8)) {ts : List Token}
    {s : σ} {input : List UInt8} {ts' : List Token} {rest : List UInt8} {s' : σ} :
    (ts', rest, s') ∈ StateParser.tokenList consume ts s input → s' = s := by
  rw [tokenList_lift]
  simp only [List.mem_map]
  rintro ⟨_, _, rfl, rfl, rfl⟩
  rfl

theorem tokenList_sound {Token : Type u} {R : Family Token}
    {consume : Token → List UInt8 → Option (List UInt8)}
    (hs : Sound R consume) {ts : List Token}
    {s : σ} {input : List UInt8} {ts' : List Token} {rest : List UInt8} {s' : σ} :
    (ts', rest, s') ∈ StateParser.tokenList consume ts s input →
      Postfix (lift R ts) input rest := by
  rw [tokenList_lift]
  simp only [List.mem_map]
  rintro ⟨⟨ts'', rest''⟩, hmem, rfl, rfl, rfl⟩
  exact Silmaril.Proofs.Formats.Tokenization.Parser.tokenList_sound hs hmem

theorem tokenList_complete {Token : Type u} {R : Family Token}
    {consume : Token → List UInt8 → Option (List UInt8)}
    (hc : Complete R consume) {ts : List Token}
    {s : σ} {input rest : List UInt8} :
    Postfix (lift R ts) input rest →
      ∃ ts' : List Token, (ts', rest, s) ∈ StateParser.tokenList consume ts s input := by
  intro hpost
  obtain ⟨ts', hmem⟩ :=
    Silmaril.Proofs.Formats.Tokenization.Parser.tokenList_complete hc hpost
  exact ⟨ts', by
    rw [tokenList_lift]
    exact List.mem_map.mpr ⟨(ts', rest), hmem, rfl⟩⟩

-- ─── State update laws for `tokenListUpdate` ─────────────────────────────────

theorem tokenListUpdate_cons {Token : Type u} (t : Token) (ts : List Token)
    (consume : Token → List UInt8 → Option (List UInt8)) (update : Token → σ → σ)
    (s : σ) (input : List UInt8) :
    StateParser.tokenListUpdate consume update (t :: ts) s input =
      (StateParser.tokenOfConsumeUpdate consume update t s input).flatMap
        fun (matched, rest, s') =>
          (StateParser.tokenListUpdate consume update ts s' rest).map
            fun (tail, rest', s'') => (matched :: tail, rest', s'') := by
  simp only [StateParser.tokenListUpdate, bind, StateParser.bind, pure, StateParser.pure]
  congr 1
  funext ⟨matched, rest, s'⟩
  exact list_flatMap_singleton _ _

theorem tokenListUpdate_append {Token : Type u}
    (consume : Token → List UInt8 → Option (List UInt8)) (update : Token → σ → σ)
    (ts₁ ts₂ : List Token) (s : σ) (input : List UInt8) :
    StateParser.tokenListUpdate consume update (ts₁ ++ ts₂) s input =
      (StateParser.tokenListUpdate consume update ts₁ s input).flatMap
        fun (r₁, mid, s') =>
          (StateParser.tokenListUpdate consume update ts₂ s' mid).map
            fun (r₂, rest, s'') => (r₁ ++ r₂, rest, s'') := by
  induction ts₁ generalizing s input with
  | nil =>
    simp [StateParser.tokenListUpdate, pure, StateParser.pure]
  | cons t ts ih =>
    rw [List.cons_append, tokenListUpdate_cons, tokenListUpdate_cons]
    rw [list_flatMap_flatMap]
    congr 1
    funext ⟨matched, rest, s'⟩
    -- use simp only (not rw) so it descends under the match introduced by funext
    simp only [ih, List.map_flatMap, List.flatMap_map]
    congr 1
    funext ⟨r₂, rest', s''⟩
    rw [List.map_map]
    congr 1

end StateParser

end Silmaril.Proofs.Formats.Tokenization
