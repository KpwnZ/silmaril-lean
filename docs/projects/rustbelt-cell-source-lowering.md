# Rust direct calls to sequential Cell imports

This C4 slice consumes the [merged Rust 2024 v1 AST][syntax] and lowers a
monomorphic free function to an ordered trace in the [sequential RustBelt Cell
model][model]. It is independent of the [mutable-borrow lowering for Stacked
and Tree Borrows][borrows].

## Source and link contract

The caller supplies an entry `FnItem`, a `Linkage` with the free-function
declarations in scope, and typed inputs in parameter order. The fragment
assumes the type names `Cell` and `i32` resolve to `core::cell::Cell` and the
primitive `i32`. The supported types are `&Cell<i32>`, `&i32`, `i32`, and
`()`. Reference inputs hold indices into a caller-supplied model handle table.
Entry parameters must have distinct names, and the entry returns `i32` or unit.

Each direct callee path must have a unique explicit `Binding` and a unique
unshadowed source declaration, resolved by identifier text. The declaration
must be monomorphic and match the primitive's exact ordered parameter and result
types. A missing result annotation denotes unit. The linker explicitly chooses
the primitive for each function name.

| Import contract | Rust signature | Native action |
| --- | --- | --- |
| `get` | `fn(&Cell<i32>) -> i32` | `.get` |
| `set` | `fn(&Cell<i32>, i32) -> ()` | `.set value` |
| `read` | `fn(&i32) -> i32` | `.read` |
| `sharedWrite` | `fn(&i32, i32) -> ()` | `.write value` |

The `sharedWrite` entry requests an attempted write for permission testing.
Once the model resolves its handle and slot, it faults with
`writeThroughShared`. Its signature is the shape of the test import;
the row supplies no Rust implementation of a shared write.

Operands are parameter paths, unit, and nonnegative unsuffixed decimal
literals (with optional Rust digit separators and a maximum of 2³¹ − 1).
An `i32` parameter input already carries all 32 bits. Parentheses around a
callee, call, or operand are allowed. The entry body admits call statements,
empty statements, and either an absent, unit, or call tail. It checks a call
tail against the entry's declared result. In model replay, a call statement
still contributes an observation to the trace after its Rust result is discarded.

For example, with `put ↦ set`, `peek ↦ get`, and `read_word ↦ read`, the checked
source may contain these declarations and entry.

```rust
fn put(c: &Cell<i32>, n: i32) { impl_set(c, n) }
fn peek(c: &Cell<i32>) -> i32 { impl_get(c) }
fn read_word(w: &i32) -> i32 { *w }

fn test(left: &Cell<i32>, right: &Cell<i32>, word: &i32) -> i32 {
    peek(right); ; (r#put)((left), 2_0); read_word(word); peek(right)
}
```

In Rust, the surrounding code can bring `core::cell::Cell` into scope and
define `impl_set` and `impl_get` using the [standard Cell API][cell-api].
The source checker reads the declared signatures. `Host.Agrees` is the
explicit semantic assumption on the implementations at the abstract import
boundary, including their state updates, observations and faults. Method
bodies and their calls are outside the v1 AST input to this lowering.

With handles `0` and `2` naming the same initial cell and handle `1` naming
an ordinary word, the fixture observes `[value 0, unit, value 19, value 20]`.
The final cell holds `20` and the ordinary word holds `19`.

## Checked relation and replay

- [`lower`][lower] returns a source diagnostic or a plan with a `Lowers`
  derivation on the original AST. Each action carries its causing expression's
  span. Source errors cover declaration resolution, signatures, arity, operand
  shape and static type, and entry interface and result type.
- [`Plan.replay`][defs] feeds the projected actions to `RustBelt.run`. Runtime
  handle lookup and slot permissions are checked there. A well-typed source
  reference can still have a missing handle, a dangling slot, or a slot whose
  tag disagrees with its source type. Replay returns the first native fault or
  the final state and all observations. The model drops prefix observations on
  failure.
- [`action_has_signature` and `runHost_eq_replay`][thms] prove the ordered
  argument sorts of each emitted primitive action and equality of the
  resolved-import execution with native replay for every `Lowers` derivation
  and initial state under `Host.Agrees`. Equality includes the first fault or
  the complete ordered observations and final state. `replay_preserves_ordinary`
  proves that successful replay preserves the ordinary-word view at each
  location.

The theorem concerns a finite sequential trace at the declared import boundary.
Rust name and type checking beyond the fragment, lifetimes, wrapper bodies,
MIR, and adequacy for the RustBelt paper are outside its scope. This increment
targets the active model directly. Connecting these resolved calls to the
[typed-import institution](rvsdg/semantics/rvsdg-import-institution.md) and
[RVSDG action scripts](rvsdg/semantics/rvsdg-action-script.md) is separate C4 work.

## Checks

```sh
targets='+Silmaril.Languages.Rust.CellLowering.Checks +Silmaril.Languages.Rust.Frontend.Checks +Silmaril.Languages.Rust.Syntax.Checks +Silmaril.Languages.Rust.Grammar.Checks +Silmaril.Semantics.Rust.RustBelt.Tests'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
for module in \
  Silmaril.Languages.Rust.CellLowering.{Defs,Lower,Thms,Checks} \
  Silmaril.Proofs.Languages.Rust.CellLowering.Replay
do
  SILMARIL_REPLAY_MODULE="$module" lake env lean -DwarningAsError=true \
    tools/compiler-explorer/Replay.lean || exit
done
```

The executable fixtures go through the v1 frontend and checker. They cover
aliased Cell updates, exact call spans, ordinary reads and forbidden shared
writes, mismatched slot types and missing handles, and invalid source interfaces
and calls. The kernel replay checks the declarations of each new module.

[syntax]: https://github.com/hiloopai/silmaril-lean/pull/5715
[model]: https://github.com/hiloopai/silmaril-lean/pull/5646
[borrows]: https://github.com/hiloopai/silmaril-lean/pull/5754
[cell-api]: https://doc.rust-lang.org/1.85.0/core/cell/struct.Cell.html
[defs]: ../../Silmaril/Languages/Rust/CellLowering/Defs.lean
[lower]: ../../Silmaril/Languages/Rust/CellLowering/Lower.lean
[thms]: ../../Silmaril/Languages/Rust/CellLowering/Thms.lean
