module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Type.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Type

public section

namespace Silmaril.Languages.Rust.Grammar

/-- On an input in the annotation fragment, production recognition succeeds
exactly at or above the spine depth. Its type, suffix and EOF byte are fixed. -/
theorem localLetTypePrefix_iff {input rest rest' : List TokenTree} {ty ty' : Ty}
    {fuel eofByte endByte depth : Nat} (h : LetTypePrefix input ty rest depth) :
    Parser.localLetTypePrefix fuel eofByte input = .ok (ty', rest', endByte) ↔
      depth ≤ fuel ∧ ty' = ty ∧ rest' = rest ∧ endByte = eofByte :=
  Proofs.Languages.Rust.Grammar.localLetTypePrefix_iff h

/-- On a scoped input head, production success derives the exact statement
and post-semicolon siblings with independent pattern and type witnesses.
The initializer is still a production expression premise. -/
theorem scopedInitializedLetPrefix_sound {fuel eofByte : Nat} {trees rest : List TokenTree}
    {stmt : Stmt} (scope : ScopedLocalLetHead eofByte trees)
    (parsed : Parser.initializedLetPrefix fuel eofByte trees = .ok (stmt, rest)) :
    ∃ pat, ScopedInitializedLet fuel eofByte trees pat stmt rest :=
  Proofs.Languages.Rust.Grammar.scopedInitializedLetPrefix_sound scope parsed

/-- The type spine bound is carried by the annotation witness. Given the
pattern weight bound and the initializer premise, the statement is recognized
through its written semicolon with the same AST and untouched siblings. -/
theorem scopedInitializedLetPrefix_complete {fuel eofByte : Nat} {trees rest : List TokenTree}
    {pat : Pattern} {stmt : Stmt} (derives : ScopedInitializedLet fuel eofByte trees pat stmt rest)
    (enough : patternWeight pat ≤ fuel) :
    Parser.initializedLetPrefix fuel eofByte trees = .ok (stmt, rest) :=
  Proofs.Languages.Rust.Grammar.scopedInitializedLetPrefix_complete derives enough

end Silmaril.Languages.Rust.Grammar
