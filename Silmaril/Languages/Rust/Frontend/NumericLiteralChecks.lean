module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Init.Data.String.Defs
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

/-!
# Numeric literal expression regressions

These checks cover the shared expression fragment. The companion
`scripts/check-rust-numeric-literal-reference.py` probes the Rust 1.85.0
Edition 2024 parser before type checking.

[Pinned literal expression grammar](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/expressions/literal-expr.md)
-/

namespace Silmaril.Languages.Rust.Frontend

private def identAt (start stop : Nat) (text : String) : Ident :=
  ⟨⟨start, stop⟩, text, false⟩

example : parseExpr "/*λ*/ 0b__1_0_" = .ok (.numericLit ⟨7, 15⟩ .binary "0b__1_0_") := by cbv
example : parseExpr "0o_7_1" = .ok (.numericLit ⟨0, 6⟩ .octal "0o_7_1") := by cbv
example : parseExpr "0x_Af_09" = .ok (.numericLit ⟨0, 8⟩ .hexadecimal "0x_Af_09") := by cbv
example : parseExpr "0x1f32" = .ok (.numericLit ⟨0, 6⟩ .hexadecimal "0x1f32") := by cbv
example : parseExpr "1." = .ok (.numericLit ⟨0, 2⟩ .decimalFloat "1.") := by cbv
example : parseExpr "1_2.3_4E-5_6" =
    .ok (.numericLit ⟨0, 12⟩ .decimalFloat "1_2.3_4E-5_6") := by cbv
example : parseExpr "7e+8_9" = .ok (.numericLit ⟨0, 6⟩ .decimalFloat "7e+8_9") := by cbv

example : parseExpr "12_3.m()" = .ok (.methodCall ⟨0, 8⟩ (.natLit ⟨0, 4⟩ "12_3")
    ⟨4, 5⟩ (identAt 5 6 "m") none ⟨6, 8⟩ []) := by cbv

example : parseExpr "1e2()" =
    .ok (.call ⟨0, 5⟩ (.numericLit ⟨0, 3⟩ .decimalFloat "1e2") []) := by cbv

example : parseExpr "(*0b1)(0xF,1e2)" =
    .ok (.call ⟨0, 15⟩ (.paren ⟨0, 6⟩ (.deref ⟨1, 5⟩ (.numericLit ⟨2, 5⟩ .binary "0b1")))
      [.numericLit ⟨7, 10⟩ .hexadecimal "0xF", .numericLit ⟨11, 14⟩ .decimalFloat "1e2"]) := by cbv

example : parseExpr "&0xF.m(1.) = a = 0o7" =
    .ok (.assign ⟨0, 20⟩
      (.borrow ⟨0, 10⟩ .immutable
        (.methodCall ⟨1, 10⟩ (.numericLit ⟨1, 4⟩ .hexadecimal "0xF") ⟨4, 5⟩
          (identAt 5 6 "m") none ⟨6, 10⟩ [.numericLit ⟨7, 9⟩ .decimalFloat "1."]))
      (.assign ⟨13, 20⟩ (.path ⟨13, 14⟩ (identAt 13 14 "a") [])
        (.numericLit ⟨17, 20⟩ .octal "0o7"))) := by cbv

private def fnPrefix (source : String) : Except Diagnostic (FnItem × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseFnPrefix stream.eofByte stream.trees

example : fnPrefix "fn f(){let x=0b1;x=1e2;(0xF)} fn g(){}" =
    .ok (⟨⟨0, 29⟩, identAt 3 4 "f", [], [], none, .mk ⟨6, 29⟩ [
      .letBind ⟨7, 17⟩ ⟨⟨11, 12⟩, identAt 11 12 "x", .immutable⟩ none
        (.numericLit ⟨13, 16⟩ .binary "0b1"),
      .exprSemi ⟨17, 23⟩ (.assign ⟨17, 22⟩ (.path ⟨17, 18⟩ (identAt 17 18 "x") [])
        (.numericLit ⟨19, 22⟩ .decimalFloat "1e2"))]
      (some (.paren ⟨23, 28⟩ (.numericLit ⟨24, 27⟩ .hexadecimal "0xF")))⟩,
      [.leaf ⟨30, 32⟩ (.word "fn"), .leaf ⟨33, 34⟩ (.word "g"),
       .group .paren ⟨34, 35⟩ ⟨35, 36⟩ [], .group .brace ⟨36, 37⟩ ⟨37, 38⟩ []]) := by cbv

private def issue {α : Type} (parsed : Except Diagnostic α) : Option (Phase × ErrorCode × Span) :=
  match parsed with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

set_option maxRecDepth 4096 in
example : (["1u8", "1f32", "0b1u8", "0o7usize", "0xFtag", "1.0f32", "1e2λ",
    "true", "false", "'a'", "b'a'", "\"a\"", "r#\"a\"#", "b\"a\"", "br\"a\"",
    "c\"a\"", "cr\"a\""]).all
    (fun s => issue (parseExpr s) == some (.parse, .expected, ⟨0, s.utf8ByteSize⟩)) = true := by cbv

example : issue (parseExpr "1e+") = some (.lex, .invalidLexeme, ⟨0, 3⟩) := by cbv
example : issue (parseExpr "0b2") = some (.lex, .invalidLexeme, ⟨0, 3⟩) := by cbv
example : issue (parseExpr "0xF tail") = some (.parse, .trailingInput, ⟨4, 8⟩) := by cbv
example : issue (parseExpr "1..2") = some (.parse, .trailingInput, ⟨1, 2⟩) := by cbv
example : issue (parseExpr "-1e2") = some (.parse, .expected, ⟨0, 1⟩) := by cbv

example : (["0b1", "0o7", "0xF", "1e2"] : List String).all (fun s =>
    issue (parseFile ("fn f(x:[T;" ++ s ++ "]){}")) == some (.parse, .expected, ⟨10, 13⟩) &&
    issue (parseExpr ("f::<" ++ s ++ ">()")) == some (.parse, .unsupported, ⟨4, 7⟩) &&
    issue (parseFile ("fn f(){let " ++ s ++ "=1;}")) == some (.parse, .expected, ⟨11, 14⟩)) =
    true := by cbv

end Silmaril.Languages.Rust.Frontend
