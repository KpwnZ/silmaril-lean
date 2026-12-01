module

public import Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Defs
import Silmaril.Proofs.Formats.Tokenization.Vocabulary.Tiktoken.Restriction

public section

namespace Silmaril.Formats.Tokenization.Vocabulary.Tiktoken

theorem cl100kRestriction_included : cl100kRestriction.Included cl100kParent :=
  Proofs.Formats.Tokenization.Vocabulary.Tiktoken.cl100kRestriction_included

theorem o200kRestriction_included : o200kRestriction.Included o200kParent :=
  Proofs.Formats.Tokenization.Vocabulary.Tiktoken.o200kRestriction_included

end Silmaril.Formats.Tokenization.Vocabulary.Tiktoken

end
