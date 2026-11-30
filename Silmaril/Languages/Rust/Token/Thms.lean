module

public import Silmaril.Languages.Rust.Token.Lex
import Silmaril.Proofs.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust

/-- Successful scanning preserves the entire input spelling and byte length,
including leading, interior, and trailing trivia. -/
public theorem lex_lossless {source : String} {raw : RawStream} (h : lex source = .ok raw) :
    String.join (raw.lexemes.map Lexeme.text) = source ∧ raw.eofByte = source.utf8ByteSize :=
  Proofs.lex_lossless h

/-- Successful scanning covers the original byte interval with contiguous spans,
including BOM, shebang, and ordinary trivia. Each span has its spelling's UTF-8 byte width. -/
public theorem lex_spansCover {source : String} {raw : RawStream} (h : lex source = .ok raw) :
    Lexeme.SpansCover 0 raw.eofByte raw.lexemes :=
  Proofs.lex_spansCover h

/-- Both byte offsets of each raw lexeme are UTF-8 code-point boundaries in the original source. -/
public theorem lex_span_endpoints {source : String} {raw : RawStream} {lexeme : Lexeme}
    (h : lex source = .ok raw) (member : lexeme ∈ raw.lexemes) :
    (⟨lexeme.span.startByte⟩ : String.Pos.Raw).IsValid source ∧
      (⟨lexeme.span.endByte⟩ : String.Pos.Raw).IsValid source :=
  Proofs.lex_span_endpoints h member

end Silmaril.Languages.Rust
