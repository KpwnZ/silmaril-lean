# Rust single-cell mutable trace fragment

This adapter consumes the Rust 2024 V1 source AST and an explicit list of free
function items in the same term namespace. The input block is the entry point.
The source interface is the one introduced by [#5715 at
`344fb756704c6ce4049aae3e93cc3338cd14199b`][syntax]. The model interfaces are the
landed [Stacked Borrows][stacked] and [Tree Borrows][tree] single-location models.
The paper citations and artifact pins are in the [Rust semantics
coverage](rust-semantics-coverage.md).

## Source rules

- The first statement initializes the sole cell with `let mut x = e;` or
  `let mut x: u8 = e;`. The fragment interprets unsuffixed decimal literals
  as bytes and rejects values outside 0–255. Initialization supplies the
  model's initial payload and root tag.
- A later `let r = &mut place;` adds a reference and emits a retag.
  A place is the original cell name or `*r` for a previously bound reference.
  Grouping parentheses are accepted in places and around reference names.
  Reference bindings may have a `mut` marker and must omit type annotations.
  Local names are unique and resolve by identifier text. An immutable reference
  binding can still write through its mutable reference.
- A statement `place = e;` emits a write of the byte evaluated from `e`.
  A place used as a statement or block tail emits a read. Explicit unit
  statements and tails, empty semicolons and a missing tail emit no action.
  Statements keep source order and the tail comes last. The final read's value,
  when present, appears in the model observations.
- A byte operand is a decimal literal, a parenthesized byte operand, or an
  explicitly instantiated unary identity call such as `(id::<u8>)(7)`.
  The callee must be an unshadowed, unqualified path resolving by name to one
  supplied item. Its declaration must have one type parameter, one immutable
  term parameter whose type names that type parameter, the same explicit
  return type, and a statement-free body returning the term parameter by name.
  The only type argument resolves to the primitive `u8` in this fragment's
  closed type namespace. The call evaluates its one byte operand and returns
  that byte without any model action. Missing type arguments, wrong types or
  arities, and other function bodies are rejected. Byte operands are closed
  expressions, so reading a place into a write or call operand is outside this
  increment.

This is a source-to-trace rule set with local place and name checks. Rust
typing, lifetime analysis, borrow checking, allocation/deallocation, shared
borrows and general calls are outside its scope. In particular, source plans
can exercise action orders that rustc would reject.

## Relation and model admission

[`Lowers`](../../Silmaril/Languages/Rust/BorrowLowering/Defs.lean) is a
syntax-directed relation on the supplied items, original block and ordered
plan. Its rules use executable side conditions for the byte and place checks.
[`lower`](../../Silmaril/Languages/Rust/BorrowLowering/Lower.lean) returns a
plan together with its `Lowers` derivation, or a source diagnostic.

- **Stacked Borrows.** `toStacked` projects the plan to native mutable retags
  and writes and returns a proof of `StackedBorrows.AdmittedTrace`. Planned
  tag numbers start at 1 for retags, with 0 for the root.
  [`stacked_project_admitted`](../../Silmaril/Languages/Rust/BorrowLowering/Thms.lean)
  proves this scope property for every successful projection of any derivation.
  The model may later fault on an issued but invalidated tag. Its replay keeps
  prefix observations. An explicit read causes projection to reject at the
  read expression; the Stacked action alphabet has no read operation.
- **Tree Borrows.** Each planned retag appends its issued index to the parent
  path, matching the native fresh-child convention on every successful prefix.
  `Plan.checkTree` runs the native trace once and returns the successful replay
  with a proof of `TreeBorrows.AdmittedTrace`, or the model's original fault.
  `tree_admitted_iff` states the exact admission criterion. Tree replay discards
  prefix observations on failure. The proof imports the body of the public
  Tree admission predicate and root constant under Lean's module system.

Each planned action carries its causing expression's span, and a plan carries
the block span. Source and projection errors identify an offending range. Spans
are opaque annotations for this adapter, so it accepts synthetic fixture spans,
does not validate byte ranges against text, and does not infer a source span
for a native replay fault.

The theorem claims are derivability, Stacked tag scope, and Tree admission by
native replay. Cross-model equivalence, a Rust or MIR semantic preservation
theorem, and paper-model adequacy are separate obligations. The [RustBelt
Cell model][rustbelt] needs a resolved primitive or typed import boundary for
its handle and calls. Connecting this source fragment and future Cell imports
to the [shared action-script/RVSDG boundary](rvsdg/semantics/rvsdg-action-script.md)
remains C4 follow-up work.

## Checks

```sh
lake build --wfail +Silmaril.Languages.Rust.BorrowLowering.Checks \
  +Silmaril.Languages.Rust.Syntax.Checks \
  +Silmaril.Semantics.Rust.StackedBorrows.Tests \
  +Silmaril.Semantics.Rust.TreeBorrows.Checks
```

The fixture checks cover the original borrow/write/read AST, Stacked's read
rejection and successful write-only prefix, both orders of nested writes, and
a sibling reborrow whose write succeeds in Tree and faults in Stacked. They
check source spans, scope/shape rejections, byte range and the identity
call's resolution, type arguments, arity and body restrictions. The order and
sibling cases describe native model replays of derived plans.

[syntax]: https://github.com/hiloopai/silmaril-lean/commit/344fb756704c6ce4049aae3e93cc3338cd14199b
[stacked]: https://github.com/hiloopai/silmaril-lean/pull/5644
[tree]: https://github.com/hiloopai/silmaril-lean/pull/5645
[rustbelt]: https://github.com/hiloopai/silmaril-lean/pull/5646
