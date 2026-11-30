module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.ExternBlock

public section

namespace Silmaril.Languages.Rust.Grammar

/-- A successful production parse derives the exact extern block and untouched
siblings. Member syntax uses the production instantiation of the shared
attribute, associated-function, identifier and type contracts. -/
theorem parseExternBlockPrefix_sound {eofByte : Nat} {trees rest : List TokenTree}
    {block : ExternBlock} (h : parseExternBlockPrefix eofByte trees = .ok (block, rest)) :
    ExternBlockPrefix productionForeignMemberGrammar trees block rest :=
  Proofs.Languages.Rust.Grammar.parseExternBlockPrefix_sound h

/-- Every extern block derived with the production member contracts parses
to the exact block and sibling remainder, for any enclosing EOF. -/
theorem parseExternBlockPrefix_complete {eofByte : Nat} {trees rest : List TokenTree}
    {block : ExternBlock} (h : ExternBlockPrefix productionForeignMemberGrammar trees block rest) :
    parseExternBlockPrefix eofByte trees = .ok (block, rest) :=
  Proofs.Languages.Rust.Grammar.parseExternBlockPrefix_complete h

end Silmaril.Languages.Rust.Grammar
