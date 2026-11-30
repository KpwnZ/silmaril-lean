module
public import Silmaril.Formats.Sqlite.Integrity.Tree.Defs
public import Silmaril.Formats.Sqlite.Integrity.Interior.Thms
public import Silmaril.Formats.Sqlite.Integrity.Decoder.Thms

/-! # The table-page reader agrees with `PageAt` -/
public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Tree

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Tree

theorem usablePrefix_get? {view : File.View} {count offset : Nat} {byte : UInt8}
    (h : (usablePrefix view count).get? offset = some byte) : view.get? offset = some byte := by
  unfold usablePrefix File.View.get? at h
  unfold File.View.get?
  split at h
  · rename_i inside
    have : offset < view.length := by simp at inside; omega
    simpa [this] using h
  · cases h

theorem readPage?_sound {file : Bytes} {header : Header} {number : Nat} {page : TablePage}
    (h : readPage? file header number = some page) : PageAt file header number page := by
  unfold readPage? at h
  cases hv : pageView? file header number with
  | none => simp [hv] at h
  | some view =>
    cases hb : view.get? (headerOffset number) with
    | none => simp [hv, hb] at h
    | some byte =>
      simp only [hv, hb, Option.bind_eq_bind, Option.bind_some] at h
      by_cases h13 : byte.toNat = 13
      · simp only [h13, ↓reduceIte] at h
        cases hd : decodeLeaf? view header.usableSize number .table with
        | none => simp [hd] at h
        | some contents =>
          by_cases hok : contents.kind = .table ∧ LeafAt view header.usableSize number contents
          · simp only [hd, Option.bind_some, hok, decide_true, ↓reduceIte, and_self,
              Option.some.injEq] at h
            subst h
            exact ⟨hok.1, view, hv, hok.2⟩
          · simp [hd, hok] at h
      · simp only [h13, ↓reduceIte] at h
        cases hd : Interior.read? view header.usableSize number with
        | none => simp [hd] at h
        | some node =>
          by_cases hkind : node.kind = .table
          · simp only [hd, Option.bind_some, hkind, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact ⟨hkind, view, hv, Interior.NodeAt.of_read? hd⟩
          · simp [hd, hkind] at h

theorem readPage?_complete {file : Bytes} {header : Header} {number : Nat} {page : TablePage}
    (h : PageAt file header number page) : readPage? file header number = some page := by
  cases page with
  | leaf contents =>
    obtain ⟨kind, view, hview, hat⟩ := h
    have htype := hat.type
    have hdecode := decodeLeaf?_of_leafAt hat
    rw [kind] at hdecode htype
    simp only [Option.mem_def] at hview
    simp [readPage?, hview, htype, LeafKind.typeByte, hdecode, kind, hat]
  | interior node =>
    obtain ⟨kind, view, hview, hat⟩ := h
    have htype := usablePrefix_get? hat.type
    rw [kind] at htype
    simp only [Option.mem_def] at hview
    simp [readPage?, hview, htype, LeafKind.interiorTypeByte, hat.read?, kind]

theorem readPage?_eq_some_iff (file : Bytes) (header : Header) (number : Nat) (page : TablePage) :
    readPage? file header number = some page ↔ PageAt file header number page :=
  ⟨readPage?_sound, readPage?_complete⟩

end Silmaril.Proofs.Formats.Sqlite.Integrity.Tree
