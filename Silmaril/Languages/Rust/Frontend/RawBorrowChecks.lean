module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

/-!
# Raw borrow syntax regressions

The [Rust 1.85.0 Reference grammar](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/expressions/operator-expr.md#borrow-operators)
and the [pinned rustc parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/expr.rs#L842-L878)
govern the syntax cases. The compiler probes wrap expressions in
`fn f() { let _ = EXPR; }` and use Rust 1.85.0 with `--edition=2024`,
`-Z parse-crate-root-only` for admission and `-Z unpretty=ast-tree` for grouping.
-/

namespace Silmaril.Languages.Rust.Frontend

private def identAt (start stop : Nat) (text : String) : Ident :=
  ⟨⟨start, stop⟩, text, false⟩

private def pathAt (start stop : Nat) (text : String) : Expr :=
  .path ⟨start, stop⟩ (identAt start stop text) []

set_option maxRecDepth 4096 in
example : parseExpr "/*λ*/ & /*β*/ raw/**/const *π" =
    .ok (.rawBorrow ⟨7, 32⟩ ⟨7, 8⟩ ⟨16, 19⟩ ⟨23, 28⟩ .immutable
      (.deref ⟨29, 32⟩ (pathAt 30 32 "π"))) := by cbv

-- Joint and separated ampersands both introduce nested borrows.
example : parseExpr "&&raw const*x.m()" =
    .ok (.borrow ⟨0, 17⟩ .immutable (.rawBorrow ⟨1, 17⟩ ⟨1, 2⟩ ⟨2, 5⟩ ⟨6, 11⟩ .immutable
      (.deref ⟨11, 17⟩ (.methodCall ⟨12, 17⟩ (pathAt 12 13 "x") ⟨13, 14⟩
        (identAt 14 15 "m") none ⟨15, 17⟩ [])))) := by cbv

example : parseExpr "& &raw mut(x)" =
    .ok (.borrow ⟨0, 13⟩ .immutable (.rawBorrow ⟨2, 13⟩ ⟨2, 3⟩ ⟨3, 6⟩ ⟨7, 10⟩ .mutable
      (.paren ⟨10, 13⟩ (pathAt 11 12 "x")))) := by cbv

example : parseExpr "&raw mut x = y = &raw const z" =
    .ok (.assign ⟨0, 29⟩
      (.rawBorrow ⟨0, 10⟩ ⟨0, 1⟩ ⟨1, 4⟩ ⟨5, 8⟩ .mutable (pathAt 9 10 "x"))
      (.assign ⟨13, 29⟩ (pathAt 13 14 "y")
        (.rawBorrow ⟨17, 29⟩ ⟨17, 18⟩ ⟨18, 21⟩ ⟨22, 27⟩ .immutable (pathAt 28 29 "z")))) := by cbv

example : parseExpr "(&raw const f)()" =
    .ok (.call ⟨0, 16⟩ (.paren ⟨0, 14⟩
      (.rawBorrow ⟨1, 13⟩ ⟨1, 2⟩ ⟨2, 5⟩ ⟨6, 11⟩ .immutable (pathAt 12 13 "f"))) []) := by cbv

-- Place classification is deferred, including for a parenthesized assignment.
example : parseExpr "&raw const(x=y)" =
    .ok (.rawBorrow ⟨0, 15⟩ ⟨0, 1⟩ ⟨1, 4⟩ ⟨5, 10⟩ .immutable
      (.paren ⟨10, 15⟩ (.assign ⟨11, 14⟩ (pathAt 11 12 "x") (pathAt 13 14 "y")))) := by cbv

example : parseExpr "&raw mut 1" =
    .ok (.rawBorrow ⟨0, 10⟩ ⟨0, 1⟩ ⟨1, 4⟩ ⟨5, 8⟩ .mutable (.natLit ⟨9, 10⟩ "1")) := by cbv

example : parseExpr "&mut raw" = .ok (.borrow ⟨0, 8⟩ .mutable (pathAt 5 8 "raw")) := by cbv
example : parseExpr "&rawconst" = .ok (.borrow ⟨0, 9⟩ .immutable (pathAt 1 9 "rawconst")) := by cbv

private def fnPrefix (source : String) : Except Diagnostic (FnItem × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseFnPrefix stream.eofByte stream.trees

-- The function prefix preserves sibling tokens and keeps raw pointer type syntax in `Ty`.
example : fnPrefix "fn f(p:*const T){ &raw const *p } fn g(){}" =
    .ok (⟨⟨0, 33⟩, identAt 3 4 "f", [],
      [⟨⟨5, 15⟩, ⟨⟨5, 6⟩, identAt 5 6 "p", .immutable⟩,
        .rawPtr ⟨7, 15⟩ ⟨7, 8⟩ ⟨8, 13⟩ .immutable (.path ⟨14, 15⟩ (identAt 14 15 "T") [])⟩],
      none, .mk ⟨16, 33⟩ [] (some (.rawBorrow ⟨18, 31⟩ ⟨18, 19⟩ ⟨19, 22⟩ ⟨23, 28⟩ .immutable
        (.deref ⟨29, 31⟩ (pathAt 30 31 "p"))))⟩,
      [.leaf ⟨34, 36⟩ (.word "fn"), .leaf ⟨37, 38⟩ (.word "g"),
       .group .paren ⟨38, 39⟩ ⟨39, 40⟩ [], .group .brace ⟨40, 41⟩ ⟨41, 42⟩ []]) := by cbv

private def issue {α : Type} (parsed : Except Diagnostic α) : Option (Phase × ErrorCode × Span) :=
  match parsed with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

example : issue (fnPrefix "fn f(p:&raw const T){}") = some (.parse, .expected, ⟨12, 17⟩) := by cbv

-- Whole, unraw words are required. Once the modifier is consumed, the
-- diagnostic points to the failing operand, including at EOF and group end.
example : ([
    ("&r#raw mut x", .trailingInput, ⟨7, 10⟩),
    ("&mut raw const x", .trailingInput, ⟨9, 14⟩),
    ("&raw r#const x", .trailingInput, ⟨5, 12⟩),
    ("&raw mutx", .trailingInput, ⟨5, 9⟩),
    ("&ra/**/w const x", .trailingInput, ⟨7, 8⟩),
    ("&=raw const x", .expected, ⟨1, 2⟩),
    ("&raw const ;", .expected, ⟨11, 12⟩),
    ("&raw mut /*λ*/", .expected, ⟨15, 15⟩),
    ("(&raw const )", .expected, ⟨12, 12⟩),
    ("*mut T", .expected, ⟨1, 4⟩),
    ("*const T", .expected, ⟨1, 6⟩)] : List (String × ErrorCode × Span)).all
    (fun (source, code, span) => issue (parseExpr source) == some (.parse, code, span)) = true := by cbv

end Silmaril.Languages.Rust.Frontend
