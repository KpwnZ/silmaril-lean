module

public import Silmaril.Languages.Rust.Grammar.MacroInvocation.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.MacroInvocation

public section

namespace Silmaril.Languages.Rust.Grammar

/-- A successful bare macro parse derives the exact path, bang, opaque group,
and untouched suffix in the declarative grammar. -/
theorem parseBareMacroInvocationPrefix_sound {eofByte : Nat} {trees rest : List TokenTree}
    {invocation : MacroInvocation}
    (h : parseBareMacroInvocationPrefix eofByte trees = .ok (invocation, rest)) :
    BareMacroInvocationPrefix trees invocation rest :=
  Proofs.Languages.Rust.Grammar.parseBareMacroInvocationPrefix_sound h

/-- Every bare invocation derivation is recognized with its exact AST and
sibling remainder, using the checked simple path correspondence. -/
theorem parseBareMacroInvocationPrefix_complete {eofByte : Nat} {trees rest : List TokenTree}
    {invocation : MacroInvocation} (h : BareMacroInvocationPrefix trees invocation rest) :
    parseBareMacroInvocationPrefix eofByte trees = .ok (invocation, rest) :=
  Proofs.Languages.Rust.Grammar.parseBareMacroInvocationPrefix_complete h

end Silmaril.Languages.Rust.Grammar
