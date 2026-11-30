module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Body.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Body

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Every derivation for the same grouped body yields the same ordered
statement ASTs, regardless of the chosen type depth bounds. -/
theorem initializedLetBody_statements_unique {trees : List TokenTree} {eofByte : Nat}
    {left right : List LetBodyEntry} (h : InitializedLetBody eofByte trees left)
    (k : InitializedLetBody eofByte trees right) :
    left.map (·.statement) = right.map (·.statement) :=
  Proofs.Languages.Rust.Grammar.initializedLetBody_statements_unique h k

/-- The complete expression parser recognizes a scoped list of declarations
inside one brace group, yielding the exact block span, statement order, and
empty tail. Each statement and its successor use the closing brace's start
as the child EOF. The outer expression layers consume four units of fuel. -/
theorem groupedInitializedLetBody_iff {eofByte : Nat} {openSpan closeSpan : Span}
    {children : List TokenTree} {entries : List LetBodyEntry} {expr : Expr}
    (derives : InitializedLetBody closeSpan.startByte children entries)
    (enough : initializedLetBodyFuel entries ≤ 8 * eofByte + 12) :
    parseExprTrees eofByte [.group .brace openSpan closeSpan children] = .ok expr ↔
      expr = .block (.mk ⟨openSpan.startByte, closeSpan.endByte⟩ (entries.map (·.statement)) none) :=
  Proofs.Languages.Rust.Grammar.groupedInitializedLetBody_iff derives enough

end Silmaril.Languages.Rust.Grammar
