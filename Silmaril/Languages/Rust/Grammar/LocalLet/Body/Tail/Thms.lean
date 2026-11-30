module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Body.Tail.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Body.Tail

public section

namespace Silmaril.Languages.Rust.Grammar

/-- A scoped brace group parses to its exact block span, ordered statement
ASTs, and declared ending. The final expression uses legacy statement
context and its terminator decides the AST carrier. All children use the
closing brace's start byte as EOF. Four units of the outer budget are
spent before parsing the children. -/
theorem groupedInitializedLetBodyWithTail_iff {eofByte : Nat} {openSpan closeSpan : Span}
    {children : List TokenTree} {entries : List LetBodyEntry} {ending : LetBodyEnding} {expr : Expr}
    (derives : InitializedLetBodyWithTail closeSpan.startByte children entries ending)
    (enough : initializedLetBodyWithTailFuel entries ending ≤ 8 * eofByte + 12) :
    parseExprTrees eofByte [.group .brace openSpan closeSpan children] = .ok expr ↔
      expr = .block (.mk ⟨openSpan.startByte, closeSpan.endByte⟩
        (entries.map (·.statement) ++ ending.statements) ending.tailExpr) :=
  Proofs.Languages.Rust.Grammar.groupedInitializedLetBodyWithTail_iff derives enough

end Silmaril.Languages.Rust.Grammar
