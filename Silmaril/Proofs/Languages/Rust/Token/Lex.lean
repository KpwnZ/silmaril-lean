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

end Silmaril.Languages.Rust
