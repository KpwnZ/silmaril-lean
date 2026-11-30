module

public import Silmaril.Languages.Rust.Grammar.LocalLet.Initializer.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.LocalLet.Initializer

public section

namespace Silmaril.Languages.Rust.Grammar

/-- On a scoped input, the initializer parser succeeds exactly at or above
the constructor depth plus two. It returns the specified AST and suffix. -/
theorem localLetInitPrefix_iff {input rest rest' : List TokenTree} {expr expr' : Expr}
    {fuel eofByte depth : Nat} (h : LetInitializerPrefix input expr rest depth) :
    Parser.localLetInitPrefix fuel eofByte input = .ok (expr', rest') ↔
      depth + 2 ≤ fuel ∧ expr' = expr ∧ rest' = rest :=
  Proofs.Languages.Rust.Grammar.localLetInitPrefix_iff h

/-- A checked statement derivation yields the production AST and unchanged
siblings after the semicolon. All three premises are declarative. -/
theorem checkedInitializedLetPrefix_complete {fuel eofByte : Nat} {trees rest : List TokenTree}
    {pat : Pattern} {stmt : Stmt} (h : CheckedInitializedLet fuel eofByte trees pat stmt rest)
    (enough : patternWeight pat ≤ fuel) :
    Parser.initializedLetPrefix fuel eofByte trees = .ok (stmt, rest) :=
  Proofs.Languages.Rust.Grammar.checkedInitializedLetPrefix_complete h enough

/-- On an independently scoped statement with adequate pattern and type
fuel, production success through the semicolon is equivalent to a checked
derivation of the exact AST and suffix. Success supplies initializer fuel
adequacy, which is absent from the input scope. -/
theorem checkedInitializedLetPrefix_iff {fuel eofByte : Nat}
    {trees rest shapeRest : List TokenTree} {shapePat : Pattern} {stmt shapeStmt : Stmt}
    (scope : BorrowInitializedLet fuel eofByte (fun _ => True) trees shapePat shapeStmt shapeRest)
    (enough : patternWeight shapePat ≤ fuel) :
    Parser.initializedLetPrefix fuel eofByte trees = .ok (stmt, rest) ↔
      CheckedInitializedLet fuel eofByte trees shapePat stmt rest :=
  Proofs.Languages.Rust.Grammar.checkedInitializedLetPrefix_iff scope enough

/-- For a brace group consisting of one checked statement, the complete
grouped expression parser returns precisely its one-statement block with
an empty tail. The inner EOF is the closing brace's start byte, and five
units of the outer budget are spent before the local let production. -/
theorem groupedInitializedLet_iff {eofByte : Nat} {openSpan closeSpan : Span}
    {trees : List TokenTree} {pat : Pattern} {stmt : Stmt} {expr : Expr}
    (derives : CheckedInitializedLet (8 * eofByte + 11) closeSpan.startByte trees pat stmt [])
    (enough : patternWeight pat ≤ 8 * eofByte + 11) :
    parseExprTrees eofByte [.group .brace openSpan closeSpan trees] = .ok expr ↔
      expr = .block (.mk ⟨openSpan.startByte, closeSpan.endByte⟩ [stmt] none) :=
  Proofs.Languages.Rust.Grammar.groupedInitializedLet_iff derives enough

end Silmaril.Languages.Rust.Grammar
