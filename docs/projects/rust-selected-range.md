# Caller-selected Rust range expressions

Call `Frontend.parseExprWith .ranges` for a complete source expression or
`Grammar.parseExprWith .ranges` for a grouped stream. The lower-level
`Grammar.Parser.expressionPrefix .ranges` takes explicit fuel and leaves
unconsumed siblings available to the caller. The two complete entries use
the production byte-based budget and require EOF.
[Source entry](../../Silmaril/Languages/Rust/Frontend/SelectedRange.lean)
[Grouped entry](../../Silmaril/Languages/Rust/Grammar/ExprPrecedence/SelectedRange.lean)

The selected layer uses the existing production tight operand parser before
looking for a range operator. Leading range punctuation can omit the lower
operand. Each written endpoint is one legacy tight operand, so calls,
methods, borrow and dereference bind inside endpoints. A range may be the
right operand of plain assignment, and assignment still associates to the
right. Both selections share the assignment continuation. Parenthesized
legacy operands and calls keep their existing child grammar.
[Production parser](../../Silmaril/Languages/Rust/Grammar/Parser.lean)

The operator reuses #6502's longest match over #6462's grouped punctuation.
`..` allows either endpoint to be absent. `..=` requires the upper
endpoint. A range ends at sibling EOF, comma or semicolon. The returned
suffix starts at that separator, with its original spacing and all following
siblings. The range records each punctuation leaf's span, its final spacing
and the endpoint ASTs. Whitespace-split dots take the ordinary expression or
postfix path. A longest ellipsis commits to the full-span unsupported
diagnostic. A second range operator commits to a chain diagnostic, including
in the upper endpoint's first position. A following equals or other
unsupported suffix gives an expected range end diagnostic at that sibling.
Those commitments apply to `.ranges`.

## Compatibility and proof scope

The `.legacy` selections are equal to the original source, grouped and
initializer prefix entries, including diagnostics. On `x..2` the old prefix
returns `x` and leaves `..2`. The existing standalone
`Frontend.parseRangeExpr` still admits only bare decimal endpoints. The
production lexer, token projections and grouping supply the same trees to
both selections. `RangeEnabledExpr` is a separate result type. Existing
lowerers accept legacy `Expr`, `Block` or `FnItem` values, so the selected
range result cannot enter them.
[Source checks](../../Silmaril/Languages/Rust/Frontend/SelectedRangeChecks.lean)

The independent `SelectedExprPrefix` uses #6519's tighter spines and
assignment-token relation, #6502's written operator and boundary relations,
and #6462's compound witness for deciding range lookahead. The constructors
record the exact range and its suffix and permit assignment above it.
`expressionPrefix_ranges_of_derivation` realizes every derivation.
`expressionPrefix_ranges_iff` recovers the exact derivation for a successful
production result on independently derivable inputs, using determinism
on that scope. `expressionWith_ranges_of_derivation` adds the complete
entry's EOF decision and first trailing-input span.
[Relations](../../Silmaril/Languages/Rust/Grammar/ExprPrecedence/SelectedRange/Defs.lean)
[Theorems](../../Silmaril/Languages/Rust/Grammar/ExprPrecedence/SelectedRange/Thms.lean)

Atom internals and grouped arguments are the #6519 production delegates.
Methods with written type arguments on an outer spine remain outside its
independent spine proof. The supplied fuel indexes each judgement. The
expression layer spends one step before either tight endpoint or a recursive
assignment right operand. The #6519 spines account for their recursive
steps. Exhaustion uses the ordinary production diagnostic, with no universal
fuel adequacy claim for the atom or argument delegates.

Range selection covers one sibling level and its right assignment spine.
Range operands inside parentheses, calls or blocks, range assignment targets,
nested or chained ranges and richer operators are outside this slice. Type,
place and other semantic validation and lowering are also outside it.

## Rust 1.85.0 Edition 2024 probes

The [pinned probe script](rust-range-precedence-probe.sh) now includes the
selected cases. It verifies rustc commit
`4d91de4e48198da2e33413efdcd9cd2cc0c46688` and compares
`-Z parse-crate-root-only`, `-Z no-analysis`, and metadata emission.
Typed borrows, dereferenced calls, open endpoints and an assignment spine
ending in a range pass all three phases. The split inclusive spelling,
ellipsis, a longer joint dot run, unparenthesized chaining and an assignment
to a range fail at root parsing in the reproduced cases. Rust parses
`1..=..2` and reaches metadata, where the endpoint types disagree. The
selected layer deliberately excludes that nested prefix endpoint.
[Pinned precedence table](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/expressions.md#expression-precedence)
[#6113 upstream pins](rust-syntax-coverage.md#pinned-upstream-references)
