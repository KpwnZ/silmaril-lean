module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Abi
import Silmaril.Proofs.Languages.Rust.Grammar.ExternBlock.Abi

public section

namespace Silmaril.Languages.Rust.Grammar

/-- The bounded decoder returns exactly the string specified by the written
ordinary or raw literal derivation. -/
theorem decodeExternAbiSpelling_iff {spelling decoded : String} :
    decodeExternAbiSpelling spelling = some decoded ↔ ExternAbiDecoded spelling.toList decoded :=
  Proofs.Languages.Rust.Grammar.decodeExternAbiSpelling_iff

/-- The production ABI gate agrees with the bounded literal relation and
the eligible name set, including the C default when the ABI is omitted. -/
theorem supportsForeignVariadicAbi_iff {abi : Option ExternAbi} :
    supportsForeignVariadicAbi abi = true ↔ ExternAbiVariadic abi :=
  Proofs.Languages.Rust.Grammar.supportsForeignVariadicAbi_iff

end Silmaril.Languages.Rust.Grammar
