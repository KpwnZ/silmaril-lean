module

public import Silmaril.Languages.Rust.Token.Group
public import Silmaril.Languages.Rust.Token.Group.Defs
import all Silmaril.Languages.Rust.Token.Group

namespace Silmaril.Languages.Rust

-- The delimiter stack is the projection of the pending physical frames.
-- The proof allows any tree accumulator, including doc attributes and split lifetimes.
private theorem collect_succeeds_iff (eofByte : Nat) (lexemes : List Lexeme)
    (reversed : List TokenTree) (pending : List OpenGroup) :
    (∃ trees, collect eofByte lexemes reversed pending = .ok trees) ↔
      scanPhysicalDelimiters (lexemes.map Lexeme.kind) (pending.map OpenGroup.delim) = some [] := by
  induction lexemes generalizing reversed pending with
  | nil => cases pending <;> simp [collect, scanPhysicalDelimiters]
  | cons lexeme rest ih =>
    obtain ⟨span, kind, text⟩ := lexeme
    cases kind <;> simp [collect, scanPhysicalDelimiters, ih]
    case closeDelim delim =>
      cases pending with
      | nil => simp [scanPhysicalDelimiters]
      | cons frame parents =>
        by_cases h : frame.delim = delim <;> simp [scanPhysicalDelimiters, h, ih]

public theorem Proofs.group_succeeds_iff_balanced (raw : RawStream) :
    (∃ stream, group raw = .ok stream) ↔
      scanPhysicalDelimiters (raw.lexemes.map Lexeme.kind) [] = some [] := by
  calc
    _ ↔ ∃ trees, collect raw.eofByte raw.lexemes [] [] = .ok trees := by
      cases h : collect raw.eofByte raw.lexemes [] [] <;> simp [group, h, Except.map]
    _ ↔ _ := collect_succeeds_iff raw.eofByte raw.lexemes [] []

public theorem Proofs.group_preserves_profile_eofByte {raw : RawStream} {stream : TokenStream}
    (h : group raw = .ok stream) : stream.profile = raw.profile ∧ stream.eofByte = raw.eofByte := by
  cases hc : collect raw.eofByte raw.lexemes [] [] with
  | error d => simp [group, hc, Except.map] at h
  | ok trees =>
    simp only [group, hc, Except.map, Except.ok.injEq] at h
    subst stream
    exact ⟨rfl, rfl⟩

private theorem literalLeaves_append (left right : List TokenTree) :
    TokenTree.literalLeavesIn (left ++ right) =
      TokenTree.literalLeavesIn left ++ TokenTree.literalLeavesIn right := by
  induction left with
  | nil => simp [TokenTree.literalLeavesIn]
  | cons tree rest ih => simp [TokenTree.literalLeavesIn, ih, List.append_assoc]

-- Walk the open frames from outermost to innermost, then read the current frame.
-- Reverse each accumulator at the tree level to preserve the order within closed groups.
private def collectedLiterals (reversed : List TokenTree) (pending : List OpenGroup) :
    List (Span × Leaf) :=
  (pending.reverse.flatMap fun frame => TokenTree.literalLeavesIn frame.parentReversed.reverse) ++
    TokenTree.literalLeavesIn reversed.reverse

private theorem collectedLiterals_doc (span : Span) (text : String)
    (reversed : List TokenTree) (pending : List OpenGroup) :
    ∃ spelling, collectedLiterals (pushDocAttribute span text reversed) pending =
      collectedLiterals reversed pending ++ [(span, .literal .string spelling)] := by
  simp only [pushDocAttribute]
  split <;>
    simp [collectedLiterals, literalLeaves_append, TokenTree.literalLeavesIn, TokenTree.literalLeaves,
      List.append_assoc]

private theorem collect_literalLeaves (eofByte : Nat) (lexemes : List Lexeme)
    (reversed : List TokenTree) (pending : List OpenGroup) (trees : List TokenTree)
    (h : collect eofByte lexemes reversed pending = .ok trees) :
    let literals := collectedLiterals reversed pending ++ lexemes.filterMap Lexeme.literalLeaf?
    literals.Sublist (TokenTree.literalLeavesIn trees) ∧
      (.docComment ∉ lexemes.map Lexeme.kind → TokenTree.literalLeavesIn trees = literals) := by
  induction lexemes generalizing reversed pending with
  | nil =>
    cases pending <;> simp_all [collect, collectedLiterals]
  | cons lexeme rest ih =>
    obtain ⟨span, kind, text⟩ := lexeme
    cases kind <;> simp only [collect] at h
    case closeDelim delim =>
      cases pending with
      | nil => simp at h
      | cons frame parents =>
        by_cases hDelim : frame.delim = delim
        · simp only [hDelim, ite_true] at h
          simpa [collectedLiterals, literalLeaves_append, TokenTree.literalLeavesIn,
            TokenTree.literalLeaves, List.filterMap_cons, Lexeme.literalLeaf?, List.append_assoc]
            using ih _ _ h
        · simp [hDelim] at h
    case docComment =>
      obtain ⟨spelling, added⟩ := collectedLiterals_doc span text reversed pending
      have included := (ih _ _ h).1
      rw [added] at included
      have skipDoc := (List.sublist_cons_self (span, Leaf.literal .string spelling)
        (rest.filterMap Lexeme.literalLeaf?)).append_left (collectedLiterals reversed pending)
      refine ⟨?_, by simp⟩
      exact skipDoc.trans (by simpa only [List.append_assoc, List.singleton_append] using included)
    all_goals
      simpa [collectedLiterals, literalLeaves_append, TokenTree.literalLeavesIn,
        TokenTree.literalLeaves, List.filterMap_cons, Lexeme.literalLeaf?, List.append_assoc]
        using ih _ _ h

public theorem Proofs.group_literalLeaves {raw : RawStream} {stream : TokenStream}
    (h : group raw = .ok stream) :
    (raw.lexemes.filterMap Lexeme.literalLeaf?).Sublist (TokenTree.literalLeavesIn stream.trees) ∧
      (.docComment ∉ raw.lexemes.map Lexeme.kind →
        TokenTree.literalLeavesIn stream.trees = raw.lexemes.filterMap Lexeme.literalLeaf?) := by
  cases hc : collect raw.eofByte raw.lexemes [] [] with
  | error d => simp [group, hc, Except.map] at h
  | ok trees =>
    simp only [group, hc, Except.map, Except.ok.injEq] at h
    subst stream
    simpa [collectedLiterals, TokenTree.literalLeavesIn] using
      collect_literalLeaves raw.eofByte raw.lexemes [] [] trees hc

end Silmaril.Languages.Rust
