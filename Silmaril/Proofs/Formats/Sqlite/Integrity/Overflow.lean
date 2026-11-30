module
public import Silmaril.Formats.Sqlite.Integrity.Overflow.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

/-! Proofs for `Silmaril.Formats.Sqlite.Integrity.Overflow`: the reader is
sound and complete for `ChainAt` and `PayloadAt`, chains are unique,
duplicate-free and of the expected length. -/
public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Overflow

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity.Overflow

/-! ## Slices -/

private theorem mapM_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, -, rest, hrest, rfl⟩ := h
    simp [mapM_length f l rest hrest]

theorem slice_length {view : File.View} {offset count : Nat} {bytes : List UInt8}
    (h : slice view offset count = some bytes) : bytes.length = count := by
  simpa using mapM_length _ _ _ h

/-! ## Chains -/

section Chain
variable {file : File.View} {g : Geometry}

theorem chainAt_inRange {page remaining : Nat} {pages : List Nat} {bytes : List UInt8}
    (h : ChainAt file g page remaining pages bytes) : InRange g page := by
  cases h with
  | last range => exact range
  | next range => exact range

theorem readChain?_sound :
    ∀ {fuel page remaining : Nat} {pages : List Nat} {bytes : List UInt8},
      readChain? file g fuel page remaining = some (pages, bytes) →
        ChainAt file g page remaining pages bytes
  | 0, _, _, _, _, h => by simp [readChain?] at h
  | fuel + 1, page, remaining, pages, bytes, h => by
    rw [readChain?] at h
    by_cases hr : InRange g page ∧ 0 < remaining
    · simp only [hr, and_self, ↓reduceIte] at h
      cases hview : pageView? file g page with
      | none => simp only [hview] at h; contradiction
      | some view =>
        simp only [hview] at h
        cases hnext : view.be? 0 4 with
        | none => simp only [hnext] at h; contradiction
        | some next =>
          simp only [hnext] at h
          by_cases hfit : remaining ≤ g.content
          · simp only [hfit, ↓reduceIte] at h
            by_cases hzero : next = 0
            · simp only [hzero, ↓reduceIte] at h
              subst hzero
              obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp h
              cases he
              exact .last hr.1 hview hr.2 hfit hnext hb
            · simp only [hzero, ↓reduceIte] at h; contradiction
          · simp only [hfit, ↓reduceIte] at h
            cases hhead : slice view 4 g.content with
            | none => simp only [hhead] at h; contradiction
            | some head =>
              cases hrest : readChain? file g fuel next (remaining - g.content) with
              | none => simp only [hhead, hrest] at h; contradiction
              | some r =>
                obtain ⟨rest, tail⟩ := r
                simp only [hhead, hrest] at h
                cases h
                exact .next hr.1 hview (by omega) hnext hhead (readChain?_sound hrest)
    · simp only [hr, ↓reduceIte] at h; contradiction

theorem readChain?_complete {page remaining : Nat} {pages : List Nat} {bytes : List UInt8}
    (h : ChainAt file g page remaining pages bytes) :
    ∀ {fuel : Nat}, pages.length ≤ fuel →
      readChain? file g fuel page remaining = some (pages, bytes) := by
  induction h with
  | last range inFile positive fits link data =>
    intro fuel hfuel
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    simp [readChain?, range, positive, inFile, link, fits, data]
  | next range inFile more link data rest ih =>
    intro fuel hfuel
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have hle : ¬ _ ≤ g.content := Nat.not_le.mpr more
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hfuel
    simp [readChain?, range, inFile, link, hle, data, ih hfuel, show 0 < _ from
      Nat.lt_of_le_of_lt (Nat.zero_le _) more]

theorem chainAt_length {page remaining : Nat} {pages : List Nat} {bytes : List UInt8}
    (h : ChainAt file g page remaining pages bytes) (hc : 0 < g.content) :
    pages.length = (remaining + g.content - 1) / g.content := by
  induction h with
  | last _ _ positive fits =>
    rw [List.length_singleton]
    symm
    apply Nat.div_eq_of_lt_le <;> omega
  | @next _ _ remaining _ _ _ _ _ _ more _ _ _ ih =>
    rw [List.length_cons, ih,
      show remaining + g.content - 1 = (remaining - g.content + g.content - 1) + g.content by
        omega,
      Nat.add_div_right _ hc]

theorem chainAt_bytes_length {page remaining : Nat} {pages : List Nat} {bytes : List UInt8}
    (h : ChainAt file g page remaining pages bytes) : bytes.length = remaining := by
  induction h with
  | last _ _ _ _ _ data => exact slice_length data
  | next _ _ more _ data _ ih =>
    rw [List.length_append, slice_length data, ih]
    omega

theorem chainAt_range {page remaining : Nat} {pages : List Nat} {bytes : List UInt8}
    (h : ChainAt file g page remaining pages bytes) : ∀ q ∈ pages, InRange g q := by
  induction h with
  | last range => intro q hq; simp at hq; exact hq ▸ range
  | next range _ _ _ _ _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact range
    · exact ih q hq

/-- From a given first page the visited pages are determined, whatever the
remaining count: each link decides whether its page is the last. -/
theorem chainAt_pages_eq {page remaining : Nat} {pages : List Nat} {bytes : List UInt8}
    (h : ChainAt file g page remaining pages bytes) :
    ∀ {remaining' : Nat} {pages' : List Nat} {bytes' : List UInt8},
      ChainAt file g page remaining' pages' bytes' → pages = pages' := by
  induction h with
  | last _ inFile _ _ link =>
    intro _ _ _ h'
    cases h' with
    | last => rfl
    | next _ inFile' _ link' _ rest' =>
      rw [inFile] at inFile'
      cases inFile'
      rw [link] at link'
      cases link'
      exact absurd (chainAt_inRange rest').1 (by decide)
  | next _ inFile _ link _ rest ih =>
    intro _ _ _ h'
    cases h' with
    | last _ inFile' _ _ link' =>
      rw [inFile] at inFile'
      cases inFile'
      rw [link] at link'
      cases link'
      exact absurd (chainAt_inRange rest).1 (by decide)
    | next _ inFile' _ link' _ rest' =>
      rw [inFile] at inFile'
      cases inFile'
      rw [link] at link'
      cases link'
      rw [ih rest']

theorem chainAt_unique {page remaining : Nat} {pages : List Nat} {bytes : List UInt8}
    (h : ChainAt file g page remaining pages bytes) :
    ∀ {pages' : List Nat} {bytes' : List UInt8},
      ChainAt file g page remaining pages' bytes' → pages = pages' ∧ bytes = bytes' := by
  induction h with
  | last _ inFile _ fits _ data =>
    intro _ _ h'
    cases h' with
    | last _ inFile' _ _ _ data' =>
      rw [inFile] at inFile'
      cases inFile'
      rw [data] at data'
      cases data'
      exact ⟨rfl, rfl⟩
    | next _ _ more' => omega
  | next _ inFile more link data rest ih =>
    intro _ _ h'
    cases h' with
    | last _ _ _ fits' => omega
    | next _ inFile' _ link' data' rest' =>
      rw [inFile] at inFile'
      cases inFile'
      rw [link] at link'
      cases link'
      rw [data] at data'
      cases data'
      obtain ⟨rfl, rfl⟩ := ih rest'
      exact ⟨rfl, rfl⟩

theorem chainAt_suffix {page remaining : Nat} {pages : List Nat} {bytes : List UInt8}
    (h : ChainAt file g page remaining pages bytes) :
    ∀ q ∈ pages, ∃ remaining' pages' bytes',
      ChainAt file g q remaining' pages' bytes' ∧ pages' <:+ pages := by
  induction h with
  | last range inFile positive fits link data =>
    intro q hq
    simp at hq
    subst hq
    exact ⟨_, _, _, .last range inFile positive fits link data, List.suffix_refl _⟩
  | next range inFile more link data rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨_, _, _, .next range inFile more link data rest, List.suffix_refl _⟩
    · obtain ⟨r, ps, bs, hc, hs⟩ := ih q hq
      exact ⟨r, ps, bs, hc, hs.trans (List.suffix_cons _ _)⟩

/-- A chain never revisits a page. A repeated page would make the chain
periodic, so it would never reach a zero link. -/
theorem chainAt_nodup {page remaining : Nat} {pages : List Nat} {bytes : List UInt8}
    (h : ChainAt file g page remaining pages bytes) : pages.Nodup := by
  induction h with
  | last => exact List.nodup_singleton _
  | next range inFile more link data rest ih =>
    refine List.nodup_cons.mpr ⟨fun hp => ?_, ih⟩
    obtain ⟨_, ps, _, hc, hs⟩ := chainAt_suffix rest _ hp
    have := chainAt_pages_eq (.next range inFile more link data rest) hc
    have hlen := hs.length_le
    rw [← this] at hlen
    simp at hlen
    omega

theorem chainAt_length_le_pageCount {page remaining : Nat} {pages : List Nat}
    {bytes : List UInt8} (h : ChainAt file g page remaining pages bytes) :
    pages.length ≤ g.pageCount := by
  have hsub : pages.toFinset ⊆ Finset.Icc 1 g.pageCount := by
    intro q hq
    have := chainAt_range h q (List.mem_toFinset.mp hq)
    simpa [InRange] using this
  calc pages.length = pages.toFinset.card := (List.toFinset_card_of_nodup (chainAt_nodup h)).symm
    _ ≤ (Finset.Icc 1 g.pageCount).card := Finset.card_le_card hsub
    _ = g.pageCount := by simp

end Chain

/-! ## The local split -/

theorem minLocal_le_maxLocal (kind : PayloadKind) (usable : Nat) :
    minLocal usable ≤ kind.maxLocal usable := by
  cases kind <;> simp only [minLocal, PayloadKind.maxLocal] <;> omega

theorem localSize_le_maxLocal {kind : PayloadKind} {usable length : Nat}
    (h : kind.maxLocal usable < length) : localSize kind usable length ≤ kind.maxLocal usable := by
  have := minLocal_le_maxLocal kind usable
  simp only [localSize, Nat.not_le.mpr h, ↓reduceIte]
  split_ifs <;> omega

theorem minLocal_le_localSize {kind : PayloadKind} {usable length : Nat}
    (h : kind.maxLocal usable < length) : minLocal usable ≤ localSize kind usable length := by
  simp only [localSize, Nat.not_le.mpr h, ↓reduceIte]
  split_ifs <;> omega

theorem localSize_lt {kind : PayloadKind} {usable length : Nat}
    (h : kind.maxLocal usable < length) : localSize kind usable length < length :=
  Nat.lt_of_le_of_lt (localSize_le_maxLocal h) h

theorem localSize_cases {kind : PayloadKind} {usable length : Nat}
    (h : kind.maxLocal usable < length) :
    (localSize kind usable length =
        minLocal usable + (length - minLocal usable) % (usable - 4) ∧
      (length - localSize kind usable length) % (usable - 4) = 0) ∨
    (localSize kind usable length = minLocal usable ∧
      kind.maxLocal usable < minLocal usable + (length - minLocal usable) % (usable - 4)) := by
  have hm := minLocal_le_maxLocal kind usable
  simp only [localSize, Nat.not_le.mpr h, ↓reduceIte]
  split_ifs with hs
  · refine Or.inl ⟨rfl, ?_⟩
    have hd := Nat.div_add_mod (length - minLocal usable) (usable - 4)
    rw [show length - (minLocal usable + (length - minLocal usable) % (usable - 4)) =
        (usable - 4) * ((length - minLocal usable) / (usable - 4)) by omega]
    exact Nat.mul_mod_right _ _
  · exact Or.inr ⟨rfl, by omega⟩

/-! ## Payloads -/

section Payload
variable {file : File.View} {g : Geometry} {page : File.View} {kind : PayloadKind}
  {payloadAt length : Nat}

theorem readPayload?_sound {payload : Payload}
    (h : readPayload? file g page kind payloadAt length = some payload) :
    PayloadAt file g page kind payloadAt length payload := by
  unfold readPayload? at h
  by_cases hsmall : length ≤ kind.maxLocal g.usable
  · simp only [hsmall, ↓reduceIte] at h
    by_cases hfit : payloadAt + length ≤ g.usable
    · simp only [hfit, ↓reduceIte] at h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inline hsmall hfit hb
    · simp only [hfit, ↓reduceIte] at h; contradiction
  · simp only [hsmall, ↓reduceIte] at h
    by_cases hfit : payloadAt + localSize kind g.usable length + 4 ≤ g.usable
    · simp only [hfit, ↓reduceIte] at h
      cases hhead : slice page payloadAt (localSize kind g.usable length) with
      | none => simp only [hhead] at h; contradiction
      | some head =>
        cases hfirst : page.be? (payloadAt + localSize kind g.usable length) 4 with
        | none => simp only [hhead, hfirst] at h; contradiction
        | some first =>
          cases hchain : readChain? file g (overflowPages g.usable length
              (localSize kind g.usable length)) first (length - localSize kind g.usable length) with
          | none => simp only [hhead, hfirst, hchain] at h; contradiction
          | some r =>
            obtain ⟨pages, tail⟩ := r
            simp only [hhead, hfirst, hchain, Option.some.injEq] at h
            subst h
            exact .spill (Nat.lt_of_not_le hsmall) hfit hhead hfirst (readChain?_sound hchain)
    · simp only [hfit, ↓reduceIte] at h; contradiction

theorem readPayload?_complete {payload : Payload} (hc : 0 < g.content)
    (h : PayloadAt file g page kind payloadAt length payload) :
    readPayload? file g page kind payloadAt length = some payload := by
  cases h with
  | inline small fits data => simp [readPayload?, small, fits, data]
  | spill spills fits data pointer chain =>
    have hlen := chainAt_length chain hc
    have hread := readChain?_complete chain (fuel :=
      overflowPages g.usable length (localSize kind g.usable length)) (by
        rw [hlen]; exact Nat.le_refl _)
    simp [readPayload?, Nat.not_le.mpr spills, fits, data, pointer, hread]

theorem readPayload?_eq_some_iff {payload : Payload} (hc : 0 < g.content) :
    readPayload? file g page kind payloadAt length = some payload ↔
      PayloadAt file g page kind payloadAt length payload :=
  ⟨readPayload?_sound, readPayload?_complete hc⟩

theorem payloadAt_unique {payload payload' : Payload}
    (h : PayloadAt file g page kind payloadAt length payload)
    (h' : PayloadAt file g page kind payloadAt length payload') : payload = payload' := by
  cases h with
  | inline small _ data =>
    cases h' with
    | inline _ _ data' => rw [data] at data'; cases data'; rfl
    | spill spills => omega
  | spill spills _ data pointer chain =>
    cases h' with
    | inline small => omega
    | spill _ _ data' pointer' chain' =>
      rw [data] at data'; cases data'
      rw [pointer] at pointer'; cases pointer'
      obtain ⟨rfl, rfl⟩ := chainAt_unique chain chain'
      rfl

theorem payloadAt_bytes_length {payload : Payload}
    (h : PayloadAt file g page kind payloadAt length payload) :
    payload.bytes.length = length := by
  cases h with
  | inline _ _ data => exact slice_length data
  | spill spills _ data _ chain =>
    simp only [List.length_append, slice_length data, chainAt_bytes_length chain]
    have := localSize_lt spills
    omega

theorem payloadAt_pages {payload : Payload}
    (h : PayloadAt file g page kind payloadAt length payload) :
    payload.pages.Nodup ∧ (∀ q ∈ payload.pages, InRange g q) ∧
      payload.pages.length ≤ g.pageCount := by
  cases h with
  | inline => simp
  | spill _ _ _ _ chain =>
    exact ⟨chainAt_nodup chain, chainAt_range chain, chainAt_length_le_pageCount chain⟩

theorem payloadAt_pages_length {payload : Payload}
    (h : PayloadAt file g page kind payloadAt length payload) (hc : 0 < g.content) :
    payload.pages.length =
      if length ≤ kind.maxLocal g.usable then 0
      else overflowPages g.usable length (localSize kind g.usable length) := by
  cases h with
  | inline small => simp [small]
  | spill spills _ _ _ chain =>
    simp only [Nat.not_le.mpr spills, ↓reduceIte]
    exact chainAt_length chain hc

theorem payloadAt_stop {payload : Payload}
    (h : PayloadAt file g page kind payloadAt length payload) :
    payload.stop ≤ g.usable ∧
      payload.stop = payloadAt + (if length ≤ kind.maxLocal g.usable then length
        else localSize kind g.usable length + 4) := by
  cases h with
  | inline small fits => simp [small, fits]
  | spill spills fits =>
    simp only [Nat.not_le.mpr spills, ↓reduceIte]
    exact ⟨fits, by omega⟩

end Payload

/-! ## Verdicts -/

section Verdict
variable {file : File.View} {g : Geometry} {page : File.View} {kind : PayloadKind}
  {payloadAt length : Nat}

theorem content_pos {g : Geometry} (h : g.Supported) : 0 < g.content := by
  have := h.usable_ge
  simp only [Geometry.content]
  omega

theorem classify_admitted_iff {payload : Payload} :
    classify file g page kind payloadAt length = .admitted payload ↔
      Supported g length ∧ PayloadAt file g page kind payloadAt length payload := by
  unfold classify Supported
  by_cases hg : g.Supported
  · by_cases hl : 2 ^ 31 ≤ length
    · simp [hg, show 2147483648 ≤ length from hl]
    · simp only [hg, not_true_eq_false, ↓reduceIte, hl, Nat.lt_of_not_le hl, and_self, true_and]
      rw [← readPayload?_eq_some_iff (content_pos hg)]
      split <;> simp_all
  · simp [hg]

theorem classify_invalid_iff :
    classify file g page kind payloadAt length = .invalid ↔
      Supported g length ∧ ∀ payload, ¬ PayloadAt file g page kind payloadAt length payload := by
  unfold classify Supported
  by_cases hg : g.Supported
  · by_cases hl : 2 ^ 31 ≤ length
    · simp [hg, show 2147483648 ≤ length from hl]
    · simp only [hg, not_true_eq_false, ↓reduceIte, hl, Nat.lt_of_not_le hl, and_self, true_and]
      simp only [← readPayload?_eq_some_iff (content_pos hg)]
      split <;> simp_all
  · simp [hg]

theorem classify_unsupported_iff :
    (∃ gap, classify file g page kind payloadAt length = .unsupported gap) ↔
      ¬ Supported g length := by
  unfold classify Supported
  by_cases hg : g.Supported
  · by_cases hl : 2 ^ 31 ≤ length
    · simp [hg, show 2147483648 ≤ length from hl]
    · simp only [hg, not_true_eq_false, ↓reduceIte, hl, Nat.lt_of_not_le hl, and_self,
        iff_false, not_exists]
      intro gap
      split <;> simp
  · simp [hg]

end Verdict

/-! ## Cells -/

section Cell
variable {file : File.View} {g : Geometry} {page : File.View} {form : CellForm} {offset : Nat}

theorem readCell?_eq_some_iff {payload : Payload} (hc : 0 < g.content) :
    readCell? file g page form offset = some payload ↔
      ∃ length payloadAt, payloadSite? page form offset = some (length, payloadAt) ∧
        PayloadAt file g page form.kind payloadAt length payload := by
  unfold readCell?
  cases hs : payloadSite? page form offset with
  | none => simp
  | some site =>
    obtain ⟨length, payloadAt⟩ := site
    simp [readPayload?_eq_some_iff hc]

theorem classifyCell_eq_some_iff {verdict : Verdict} :
    classifyCell file g page form offset = some verdict ↔
      ∃ length payloadAt, payloadSite? page form offset = some (length, payloadAt) ∧
        classify file g page form.kind payloadAt length = verdict := by
  unfold classifyCell
  cases payloadSite? page form offset with
  | none => simp
  | some site => obtain ⟨length, payloadAt⟩ := site; simp

theorem classifyCell_eq_none_iff :
    classifyCell file g page form offset = none ↔ payloadSite? page form offset = none := by
  unfold classifyCell
  simp

theorem classifyCell_admitted_iff {payload : Payload} :
    classifyCell file g page form offset = some (.admitted payload) ↔
      ∃ length payloadAt, payloadSite? page form offset = some (length, payloadAt) ∧
        Supported g length ∧ PayloadAt file g page form.kind payloadAt length payload := by
  simp only [classifyCell_eq_some_iff, classify_admitted_iff]

theorem classifyCell_invalid_iff :
    classifyCell file g page form offset = some .invalid ↔
      ∃ length payloadAt, payloadSite? page form offset = some (length, payloadAt) ∧
        Supported g length ∧
          ∀ payload, ¬ PayloadAt file g page form.kind payloadAt length payload := by
  simp only [classifyCell_eq_some_iff, classify_invalid_iff]

theorem classifyCell_unsupported_iff :
    (∃ gap, classifyCell file g page form offset = some (.unsupported gap)) ↔
      ∃ length payloadAt, payloadSite? page form offset = some (length, payloadAt) ∧
        ¬ Supported g length := by
  simp only [classifyCell_eq_some_iff]
  constructor
  · rintro ⟨gap, length, payloadAt, hs, hc⟩
    exact ⟨length, payloadAt, hs, classify_unsupported_iff.mp ⟨gap, hc⟩⟩
  · rintro ⟨length, payloadAt, hs, hn⟩
    obtain ⟨gap, hc⟩ := classify_unsupported_iff.mpr hn
    exact ⟨gap, length, payloadAt, hs, hc⟩

end Cell

end Silmaril.Proofs.Formats.Sqlite.Integrity.Overflow
