# Checked signed-int templates

A [template] contains ordered local initializers and a statement tree with
kinded holes. `Program.instantiate` checks the program and a filling table,
then lowers to `Flow.Body Unit Compact.Expr`. The body runs with
`Compact.flowSemantics`, the signed-int evaluator used by the [Flow adapter].
The wire version is specific to this prototype.

## Slots and contracts

- A slot is an absolute index. Parameters occupy the first `arity` slots,
  and successful leading declarations append slots. An initializer sees the
  parameters and earlier declarations. The statement tree sees all leading
  declarations. The caller supplies exactly `arity` representable signed
  32-bit integers. `Program.inspect` checks this entry condition before running.
- Expression and statement IDs have distinct Lean types. Each references a
  zero-based position in the contract and filling tables. A position has one
  kind and one filling, even if the ID appears more than once. Tables must
  align exactly, including any unused entries.
- An expression contract supplies the expected result type (`i32` in this
  dialect) and the length of the slot prefix the expression can read. The
  occurrence must have the entire prefix in scope. A later occurrence can
  have more slots in scope, and its fill still reads the same prefix. For example,
  a fill for a one-slot contract cannot read slot 1 after a declaration adds
  it. This is explicit access to existing bindings by slot, with no name
  lookup or renaming.
- A statement contract supplies a readable entry prefix. On fallthrough the
  entire entry store is preserved, including slots outside that prefix.
  Statements can also return early or stop. Fills support skip, return,
  branch and sequence with compact expressions. The checker rejects every
  declaration inside a statement fill, including inside either branch.
  There are no declarations or scope exits inside the template statement
  tree. These restrictions keep declaration slots stable across branches.
- The signed-int expression grammar supports scoped reads, nonnegative
  representable literals, checked addition and greater-than. The checker
  rejects missing or extra fills, kind or context mismatches, and expressions
  outside this grammar's literal or slot bounds. Other result types are
  outside the signed-int projection. Static checking leaves runtime overflow
  possible. A future cast needs a semantic definedness precondition for the
  chosen conversion profile in addition to a result type and slot context.

## Execution and theorems

[`Program.run_agrees`][theorems] applies to every pair of successfully checked
fillings and every pair of entries related by the chosen store relation.
Each fixed expression and each hole must agree locally on related stores.
The relation must also survive pushing the same value on both sides. The
proof uses Flow's agreement laws for bind and declaration lists, reusing the
updated relation for each following operation. Both sides must return the
same value with related final stores, both fall through with related final
stores, or both stop with the same reason. The theorem permits matching
stops. Its premises are local evaluations and statement executions.

[`doubling_run`][theorems] is a definedness and result theorem for [doubling].
Hole 0 occurs twice in the initializer of slot 1. For any checked filling and
valid entry, if the expression succeeds with `v` in `[-1073741824, 1073741823]`, then
both reads of the fill succeed on the same entry and signed addition yields
`v + v` without overflow. If statement hole 1 falls through on that updated
entry, preserving the store, the body returns `v + v` with the store extended
by that value. Early return and statement errors fall outside that local
premise. The regressions cover both endpoints and adjacent inputs that cause signed
overflow when used to fill the initializer.

## Inspect and check

From the repository root with the pinned toolchain:

```sh
lake build --wfail +Silmaril.Compiler.C.Compact.Template.Thms \
  +Silmaril.Compiler.C.Compact.Template.Examples \
  +Silmaril.Compiler.C.Compact.Flow.Examples
lake env lean -DautoImplicit=false -DwarningAsError=true tests/cerberus/CompactTemplate.lean
for module in Silmaril.Proofs.Compiler.C.CompactTemplate Silmaril.Compiler.C.Compact.Template.Thms; do
  SILMARIL_REPLAY_MODULE="$module" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
done
```

The [test] compares the canonical bytes to the fixture, checks a decoded AST
and re-encoding, exercises distinct fills and rejection cases, prints the
theorem axiom inventories, and shows example evaluation results. `copyArgument`
returns 40 on entry `#[20]`. `testArgument` returns 2 on that entry and returns
early with 9 on entry `#[0]`.

The [fixture] uses the versioned root
`(compact-c-template-i32-v1 arity contracts locals code)`. Both lists use
`$list`. The form `(expr-i32 n)` declares an expression contract and
`(stmt-preserve n)` declares a statement contract for a prefix of length
`n`. A hole occurrence uses `(expr-hole id)` or `(stmt-hole id)`.
`(fixed term)` embeds a compact signed-int expression. The decoder checks
the document version, arities, kinds and lexical scopes before returning a
template. Fillings are provided as Lean AST values.

The prototype operates on explicit ASTs and a deterministic signed-int store.
C++ deduction, overload resolution, preprocessing, source-origin tracking,
casts, memory effects, block lifetime and a general C or Core refinement
theorem are outside its scope.

[template]: ../../../Silmaril/Compiler/C/Compact/Template/Defs.lean
[Flow adapter]: ../../../Silmaril/Compiler/C/Compact/Flow/Thms.lean
[theorems]: ../../../Silmaril/Compiler/C/Compact/Template/Thms.lean
[doubling]: ../../../Silmaril/Compiler/C/Compact/Template/Examples.lean
[fixture]: ../../../examples/compiles-to/compact-template/doubling.sexp
[test]: ../../../tests/cerberus/CompactTemplate.lean
