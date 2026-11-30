module

public import Silmaril.Languages.Rust.Grammar.Items
import Silmaril.Languages.Rust.Token.Group
import Silmaril.Languages.Rust.Token.Lex

/-! # Raw-source facade for Rust file items -/

namespace Silmaril.Languages.Rust.Frontend

/-- Lex, group, and parse a complete Rust file in the general item fragment,
including `unsafe extern` blocks, macro invocations and named `macro_rules!`
definitions. Inline modules use the same item grammar. Spans and diagnostics
use original source byte offsets. -/
public def parseItemFile (source : String) : Except Diagnostic ItemFile := do
  let raw ← lex source
  let stream ← group raw
  Grammar.parseItemFile stream

end Silmaril.Languages.Rust.Frontend
