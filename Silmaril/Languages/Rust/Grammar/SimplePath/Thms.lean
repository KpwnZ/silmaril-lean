module

public import Silmaril.Languages.Rust.Grammar.SimplePath.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.SimplePath

public section

namespace Silmaril.Languages.Rust.Grammar

/-- A successful simple path parse derives the exact AST and remaining siblings. -/
theorem parseSimplePathPrefix_sound {eofByte : Nat} {description : String}
    {trees rest : List TokenTree} {path : SimplePath}
    (h : parseSimplePathPrefix eofByte trees description = .ok (path, rest)) :
    SimplePathPrefix trees path rest :=
  Proofs.Languages.Rust.Grammar.parseSimplePathPrefix_sound h

/-- Every simple path derivation is recognized, independently of the diagnostic
offset and segment description supplied by the caller. -/
theorem parseSimplePathPrefix_complete {eofByte : Nat} {description : String}
    {trees rest : List TokenTree} {path : SimplePath} (h : SimplePathPrefix trees path rest) :
    parseSimplePathPrefix eofByte trees description = .ok (path, rest) :=
  Proofs.Languages.Rust.Grammar.parseSimplePathPrefix_complete h

end Silmaril.Languages.Rust.Grammar
