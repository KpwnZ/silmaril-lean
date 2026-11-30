module

public import Silmaril.Machine.Lemon.Grammar.Defs
public import Mathlib.Data.List.Forall2

@[expose] public section
namespace Silmaril.Machine.Lemon.Compilation.Grammar.Proofs

open Silmaril.Formats.Lemon.Runtime

variable {C A K S R T V W O D I N : Type}
variable {spec : Spec C A K S R T V W O D} {src : CallModel I} {dst : CallModel N}
variable {resources : Resources} {rel : I → N → Prop}

/-- Split the target receipts at the same call boundary as the source receipts. -/
private theorem splitCalls {xs ys : List I} {zs : List N}
    (h : List.Forall₂ rel (xs ++ ys) zs) :
    ∃ left right, zs = left ++ right ∧ List.Forall₂ rel xs left ∧ List.Forall₂ rel ys right := by
  induction xs generalizing zs with
  | nil => exact ⟨[], zs, rfl, .nil, h⟩
  | cons x xs ih =>
    cases h with
    | cons related tail =>
      obtain ⟨left, right, rfl, hleft, hright⟩ := ih tail
      exact ⟨_ :: left, right, rfl, .cons related hleft, hright⟩

variable (transfer : ∀ {i n}, rel i n → src.Refines dst i n)
include transfer

private theorem reserve {context used stack world ok stack' world' calls actual}
    (h : Reserve spec src resources context used stack world ok stack' world' calls)
    (related : List.Forall₂ rel calls actual) :
    Reserve spec dst resources context used stack world ok stack' world' actual := by
  cases h with
  | room fits => cases related; exact .room fits
  | fixedFull full fixed => cases related; exact .fixedFull full fixed
  | atLimit configured full defined limit hquery =>
    cases related with
    | cons query tail =>
      cases tail
      have q := transfer query
      exact .atLimit configured full defined limit
        ⟨q.hook.trans hquery.1, q.agrees _ _ hquery.2.1, q.queryWrites _ hquery.2.2⟩
  | resize configured full defined size larger bounded noWrap hquery hresize hmem =>
    rename_i _ _ _ address _
    cases related with
    | cons query tail =>
      cases tail with
      | cons resize tail =>
        cases tail
        have q := transfer query
        have r := transfer resize
        refine .resize configured full defined size larger bounded noWrap
          ⟨q.hook.trans hquery.1, q.agrees _ _ hquery.2.1, q.queryWrites _ hquery.2.2⟩
          ⟨hresize.1, r.hook.trans hresize.2.1, r.agrees _ _ hresize.2.2⟩ ?_
        cases address <;> simp only [Resources.resizeResult] at hmem ⊢
        · exact fun span hs => r.preserved span (hmem span hs)
        · exact ⟨hmem.1, r.writable _ hmem.2.1, hmem.2.2.1,
            fun span hs => r.copied span _ (hmem.2.2.2 span hs)⟩

private theorem feed {context extra input stack block world stack' block' world' events calls actual}
    (h : Feed spec src resources context extra input stack block world stack' block' world' events calls)
    (related : List.Forall₂ rel calls actual) :
    Feed spec dst resources context extra input stack block world stack' block' world' events actual := by
  induction h generalizing actual with
  | shift token action room => exact .shift token action (reserve transfer room related)
  | reduce action enough room apply _ ih =>
    obtain ⟨_, _, rfl, hleft, hright⟩ := splitCalls related
    exact .reduce action enough (reserve transfer room hleft) apply (ih hright)
  | accept action apply => cases related; exact .accept action apply
  | error action onError onDiscard => cases related; exact .error action onError onDiscard
  | overflow action full cleanup onOverflow =>
    exact .overflow action (reserve transfer full related) cleanup onOverflow

private theorem dispose {live before after events calls actual}
    (h : spec.dispose src live before after events calls)
    (related : List.Forall₂ rel calls actual) : spec.dispose dst live before after events actual := by
  obtain ⟨cleaned, cleanup, owns, released⟩ := h
  refine ⟨cleaned, cleanup, owns, ?_⟩
  cases hstack : live.stackStorage <;> simp only [Spec.releaseStack, hstack] at released ⊢
  · obtain ⟨rfl, rfl⟩ := released
    cases related
    exact ⟨rfl, rfl⟩
  · obtain ⟨growth, _, configured, domain, frees, rfl, hook, agrees⟩ := released
    cases related with
    | cons call tail =>
      cases tail
      have r := transfer call
      exact ⟨growth, _, configured, domain, frees, rfl, r.hook.trans hook, r.agrees _ _ agrees⟩

theorem outcome {before req result calls events after actual}
    (h : Outcome spec src resources before req result calls events after)
    (related : List.Forall₂ rel calls actual) :
    Outcome spec dst resources before req result actual events after := by
  cases h with
  | init raw => cases related; exact .init raw
  | allocNull alloc observed =>
    cases related with
    | cons call tail =>
      cases tail
      have r := transfer call
      exact .allocNull alloc ⟨r.hook.trans observed.1, r.agrees _ _ observed.2⟩
  | alloc fresh owned memory aligned alloc observed =>
    cases related with
    | cons call tail =>
      cases tail
      have r := transfer call
      exact .alloc fresh owned (r.writable _ memory) aligned alloc ⟨r.hook.trans observed.1, r.agrees _ _ observed.2⟩
  | push active hfeed => exact .push active (feed transfer hfeed related)
  | finalize active hdispose => exact .finalize active (dispose transfer hdispose related)
  | free active hdispose release observed =>
    obtain ⟨_, _, rfl, hleft, hright⟩ := splitCalls related
    cases hright with
    | cons call tail =>
      cases tail
      have r := transfer call
      exact .free active (dispose transfer hdispose hleft) release ⟨r.hook.trans observed.1, r.agrees _ _ observed.2⟩
  | freeNull enabled => cases related; exact .freeNull enabled
  | fallback query => cases related; exact .fallback query

omit transfer in
private theorem reserveInline {context used block world ok block' world'}
    (h : Reserve spec src resources context used block world ok block' world' [])
    (inline : block = .inline) :
    block' = .inline ∧ world' = world ∧
      (if ok then used < spec.layout.capacity else used = spec.layout.capacity) := by
  subst block
  cases h with
  | room fits => exact ⟨rfl, rfl, fits⟩
  | fixedFull full _ => exact ⟨rfl, rfl, full⟩

omit transfer in
theorem feedInline {context extra input stack block world stack' block' world' events calls}
    (h : Feed spec src resources context extra input stack block world stack' block' world' events calls)
    (inline : block = .inline) (quiet : calls = []) :
    block' = .inline ∧ Silmaril.Formats.Lemon.Runtime.Feed spec.machine spec.handler spec.layout.capacity
      context extra input stack world stack' world' events := by
  induction h with
  | shift token action room =>
    cases quiet
    obtain ⟨rfl, rfl, fits⟩ := reserveInline room inline
    exact ⟨rfl, .shift token fits action⟩
  | reduce action enough room apply _ ih =>
    obtain ⟨hg, hr⟩ := List.append_eq_nil_iff.mp quiet
    cases hg
    obtain ⟨checked, rfl, fits⟩ := reserveInline room inline
    obtain ⟨final, tail⟩ := ih checked hr
    exact ⟨final, .reduce action enough fits apply tail⟩
  | accept action apply => exact ⟨inline, .accept action apply⟩
  | error action report discard => exact ⟨inline, .error action report discard⟩
  | overflow action full cleanup onOverflow =>
    cases quiet
    obtain ⟨rfl, before, filled⟩ := reserveInline full inline
    cases before
    exact ⟨rfl, .overflow filled action cleanup onOverflow⟩

end Silmaril.Machine.Lemon.Compilation.Grammar.Proofs
