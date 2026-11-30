module

public import Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.Lex
import Init.Data.String.Lemmas.Intercalate

namespace Silmaril.Languages.Rust

private theorem scan_reconstruct (chars : List Char) (offset : Nat) (reversed : List Lexeme)
    {out : List Lexeme} (h : scan chars offset reversed = .ok out) :
    out.flatMap (·.text.toList) = reversed.reverse.flatMap (·.text.toList) ++ chars := by
  induction chars, offset, reversed using scan.induct generalizing out with
  | case1 offset reversed =>
    simp only [scan.eq_def, Except.ok.injEq] at h
    subst out
    simp
  | case2 offset reversed c rest kind width step text stop ih =>
    rw [scan.eq_def] at h
    simp only [step] at h
    rw [ih h, List.reverse_cons, List.flatMap_append]
    simp only [text, List.flatMap_cons, List.flatMap_nil, List.append_nil, String.toList_ofList,
      List.append_assoc, List.cons_append, List.take_append_drop]
  | case3 offset reversed c rest code width message step =>
    rw [scan.eq_def] at h
    simp [step] at h

private theorem scanShebang_reconstruct (chars : List Char) (offset : Nat)
    (reversed : List Lexeme) {out : List Lexeme}
    (h : scanShebang chars offset reversed = .ok out) :
    out.flatMap (·.text.toList) = reversed.reverse.flatMap (·.text.toList) ++ chars := by
  unfold scanShebang at h
  split at h
  · rw [scan_reconstruct _ _ _ h, List.reverse_cons, List.flatMap_append]
    simp [List.append_assoc]
  · exact scan_reconstruct chars offset reversed h

private theorem scanSource_reconstruct (chars : List Char) {out : List Lexeme}
    (h : scanSource chars = .ok out) : out.flatMap (·.text.toList) = chars := by
  cases chars with
  | nil => simpa using scanShebang_reconstruct [] 0 [] h
  | cons c rest =>
    simp only [scanSource] at h
    split at h
    · simpa using scanShebang_reconstruct rest _ _ h
    · simpa using scanShebang_reconstruct (c :: rest) 0 [] h

public theorem Proofs.lex_lossless {source : String} {raw : RawStream}
    (h : lex source = .ok raw) :
    String.join (raw.lexemes.map Lexeme.text) = source ∧ raw.eofByte = source.utf8ByteSize := by
  simp only [lex] at h
  cases hs : scanSource source.toList with
  | error d => simp [hs, Except.map] at h
  | ok lexemes =>
    simp only [hs, Except.map, Except.ok.injEq] at h
    subst raw
    refine ⟨String.toList_inj.mp ?_, rfl⟩
    simpa [String.toList_join, List.flatMap_map, Function.comp_def] using
      scanSource_reconstruct source.toList hs

private theorem spansCover_append {start mid stop : Nat} {before after : List Lexeme}
    (left : Lexeme.SpansCover start mid before) (right : Lexeme.SpansCover mid stop after) :
    Lexeme.SpansCover start stop (before ++ after) := by
  induction before generalizing start with
  | nil =>
    change start = mid at left
    simpa only [left, List.nil_append] using right
  | cons lexeme before ih =>
    obtain ⟨lo, hi, rest⟩ := left
    exact ⟨lo, hi, ih rest⟩

private theorem spansCover_push {start offset : Nat} {reversed : List Lexeme}
    (covered : Lexeme.SpansCover start offset reversed.reverse) (kind : RawKind) (text : String) :
    Lexeme.SpansCover start (offset + text.utf8ByteSize)
      (⟨⟨offset, offset + text.utf8ByteSize⟩, kind, text⟩ :: reversed).reverse := by
  rw [List.reverse_cons]
  exact spansCover_append covered ⟨rfl, rfl, rfl⟩

private theorem utf8ByteSize_take_add_drop (chars : List Char) (width : Nat) :
    (String.ofList (chars.take width)).utf8ByteSize +
      (String.ofList (chars.drop width)).utf8ByteSize = (String.ofList chars).utf8ByteSize := by
  rw [← String.utf8ByteSize_append, ← String.ofList_append, List.take_append_drop]

private theorem scan_spansCover (chars : List Char) (offset : Nat) (reversed : List Lexeme)
    {out : List Lexeme} (h : scan chars offset reversed = .ok out) {start : Nat}
    (covered : Lexeme.SpansCover start offset reversed.reverse) :
    Lexeme.SpansCover start (offset + (String.ofList chars).utf8ByteSize) out := by
  induction chars, offset, reversed using scan.induct generalizing out with
  | case1 offset reversed =>
    simp only [scan.eq_def, Except.ok.injEq] at h
    subst out
    simpa using covered
  | case2 offset reversed c rest kind width step text stop ih =>
    rw [scan.eq_def] at h
    simp only [step] at h
    have result := ih h (spansCover_push covered kind text)
    have size := utf8ByteSize_take_add_drop (c :: rest) (width + 1)
    change text.utf8ByteSize + (String.ofList (rest.drop width)).utf8ByteSize =
      (String.ofList (c :: rest)).utf8ByteSize at size
    simpa only [stop, Nat.add_assoc, size] using result
  | case3 offset reversed c rest code width message step =>
    rw [scan.eq_def] at h
    simp [step] at h

private theorem scanShebang_spansCover (chars : List Char) (offset : Nat)
    (reversed : List Lexeme) {out : List Lexeme} (h : scanShebang chars offset reversed = .ok out)
    {start : Nat} (covered : Lexeme.SpansCover start offset reversed.reverse) :
    Lexeme.SpansCover start (offset + (String.ofList chars).utf8ByteSize) out := by
  unfold scanShebang at h
  split at h
  · have result := scan_spansCover _ _ _ h (spansCover_push covered .shebang _)
    simpa only [Nat.add_assoc, utf8ByteSize_take_add_drop] using result
  · exact scan_spansCover chars offset reversed h covered

private theorem scanSource_spansCover (chars : List Char) {out : List Lexeme}
    (h : scanSource chars = .ok out) : Lexeme.SpansCover 0 (String.ofList chars).utf8ByteSize out := by
  cases chars with
  | nil => simpa only [Nat.zero_add] using scanShebang_spansCover [] 0 [] h rfl
  | cons c rest =>
    simp only [scanSource] at h
    split at h
    · have result := scanShebang_spansCover rest _ _ h (start := 0) ⟨rfl, by simp, rfl⟩
      simpa only [String.ofList_cons, String.utf8ByteSize_append] using result
    · simpa only [Nat.zero_add] using scanShebang_spansCover (c :: rest) 0 [] h rfl

public theorem Proofs.lex_spansCover {source : String} {raw : RawStream}
    (h : lex source = .ok raw) : Lexeme.SpansCover 0 raw.eofByte raw.lexemes := by
  simp only [lex] at h
  cases hs : scanSource source.toList with
  | error d => simp [hs, Except.map] at h
  | ok lexemes =>
    simp only [hs, Except.map, Except.ok.injEq] at h
    subst raw
    simpa using scanSource_spansCover source.toList hs

private theorem spansCover_drop {start stop : Nat} {before after : List Lexeme}
    (covered : Lexeme.SpansCover start stop (before ++ after)) :
    Lexeme.SpansCover (start + (String.join (before.map Lexeme.text)).utf8ByteSize) stop after := by
  induction before generalizing start with
  | nil => simpa using covered
  | cons lexeme before ih =>
    change Lexeme.SpansCover start stop (lexeme :: (before ++ after)) at covered
    obtain ⟨_, hi, tail⟩ := covered
    simpa only [hi, List.map_cons, String.join_cons, String.utf8ByteSize_append, Nat.add_assoc]
      using ih tail

public theorem Proofs.lex_span_endpoints {source : String} {raw : RawStream} {lexeme : Lexeme}
    (h : lex source = .ok raw) (member : lexeme ∈ raw.lexemes) :
    (⟨lexeme.span.startByte⟩ : String.Pos.Raw).IsValid source ∧
      (⟨lexeme.span.endByte⟩ : String.Pos.Raw).IsValid source := by
  obtain ⟨before, after, split⟩ := List.append_of_mem member
  have covered := Proofs.lex_spansCover h
  rw [split] at covered
  have tail := spansCover_drop covered
  rw [Nat.zero_add] at tail
  obtain ⟨lo, hi, _⟩ := tail
  have spelling := (Proofs.lex_lossless h).1
  rw [split, List.map_append, String.join_append, List.map_cons, String.join_cons] at spelling
  constructor
  · refine String.Pos.Raw.isValid_iff_exists_append.mpr ⟨_, _, spelling.symm, ?_⟩
    exact String.Pos.Raw.ext lo
  · rw [← String.append_assoc] at spelling
    refine String.Pos.Raw.isValid_iff_exists_append.mpr ⟨_, _, spelling.symm, ?_⟩
    apply String.Pos.Raw.ext
    rwa [String.byteIdx_rawEndPos, String.utf8ByteSize_append]

end Silmaril.Languages.Rust
