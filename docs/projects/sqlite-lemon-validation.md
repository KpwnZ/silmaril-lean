# Validating compiled Lemon parser bags

Prove the parser lifecycle against a canonical Lir bag once. For each new
SQLite build, bind the relocated code and table bytes and prove that the
installed assembly implements those same Lir definitions. The transfer
theorem produces the existing x86 parser contract. A proof for an independently
lifted Lir program needs a refinement to the canonical program before it can
reuse the canonical proof.

```mermaid
flowchart LR
  G["Lemon grammar, actions, allocator policy"] -->|"prove IR.BagContract once"| I["Canonical Lir definitions and provider contract"]
  A["Each linked SQLite build"] -->|"prove Validation for its loaded bytes"| I
  I -->|"Validation.sound"| N["Native public entry contract"]
  N -->|"Driver.runs and caller invariant"| D["Explicit pushes and EOF"]
  D -->|"InlineSyntax and source theorem #6076"| T["Grammar derivation and original token yield"]
```

## Interfaces

- The grammar lifecycle defines `Grammar.Outcome` for Init, Alloc, Push,
  Finalize, Free and Fallback. It uses the grammar machine, action handler, parser ledger, layout, and
  allocator policy. Each execution model supplies a `Grammar.CallModel`
  for actual provider receipts. `Grammar.Outcome.transport` preserves a
  derivation under pointwise receipt refinement, preserving the final
  abstract state, event order and call order. `Grammar.Feed.toFixedInline`
  projects a push with inline storage and no allocator calls to the
  original fixed-capacity abstract runtime with the same handler. The native
  specialization keeps the `Compilation.ValidCompilation` entry point and
  its SysV representation, ownership, arena, scratch and reserved-byte
  conditions.
  [Grammar lifecycle](../../Silmaril/Machine/Lemon/Grammar/Defs.lean) ·
  [Native specialization](../../Silmaril/Machine/Lemon/Compilation/Defs.lean)
- The Lir bag installs the selected definitions at their concrete function
  numbers in one program. The export map selects a member of that inventory.
  `Bag.ofInventory` draws the bodies from a `Semantics.FunctionBag`
  inventory. Installation checks the actual program table. The
  per-method contract requires successful `Prog.start`, a finite routed
  return, and correctness of every such return. An internal call runs with
  Lir's real activation stack. A provider call records the actual argument
  and result words and linear memory at entry and resume. The behavior
  theorem uses deterministic `Lir.step` to exclude traps, stuck execution
  and divergence. `IR.BagContract` adds the grammar lifecycle, ABI-word
  projection, entry and exit representation, ordered semantic events, and
  framing outside the permitted linear-memory write set. Its storage
  predicate describes allocation rights inside flat Lir memory.
  [Lir method and bag](../../Silmaril/Machine/CBackend/Lir/Bag/Defs.lean) ·
  [Behavior theorem](../../Silmaril/Machine/CBackend/Lir/Bag/Thms.lean)
- The assembly bag binds each export's decoded entry instruction to a
  `Machine.Link.Contract.Image` through the parser's `Entries` map.
  `AssemblyBag.Run` executes the loaded bytes through `Str9FsXN.step`.
  Each ordinary retirement must start in owned executable code. Watched
  direct stack hooks and indirect outer allocator callbacks cross actual
  call and return boundaries. Each provider runs in its declared
  executable image, disjoint from parser code, within the original
  per-step write bounds. Ordinary calls within either side run normally.
  Provider bodies have no nested watched calls or parser reentry in this
  scope. An internal helper may belong to an owner's code scope. In
  particular, ownership slices can split a linked section containing both
  parser code and a watched local stack hook.
  [Assembly bag](../../Silmaril/Machine/Lemon/Compilation/Bag/Defs.lean)
- Validation quantifies over each native entry admitted by the independent
  ABI, representation, frame and readiness conditions. The
  witness must produce a related IR entry and, given a finite IR return,
  exhibit a finite nonfaulting native run. Every admitted native
  first-return must match an actual return of the canonical IR, with
  return ABI, ordered provider identity and receipts, and related final
  memory, result and effects. This direction preserves all permitted
  outcomes, including allocator failure and its world changes. The
  representation adequacy premises transfer logical ownership and each
  observed event list. Given these facts, the theorem constructs both
  the existence and universal postcondition of `Native.Total` via
  `AssemblyBag.Contract.toValidCompilation`.
  [Validation](../../Silmaril/Machine/Lemon/Compilation/Validation/Thms.lean)

The public C-backend Lir used by the x86 backend has byte-addressed
linear memory, explicit direct calls and returns, and distinct behaviors
for trapping, getting stuck or diverging. Indirect native
callbacks are represented by bindings to concrete direct Lir providers.
For a fixed installation the theorem covers the admitted callbacks for
which the binding, scope and trace obligations hold. A proof can quantify
over installations satisfying an independently specified provider
contract and instantiate it at link time. In either case the closure
requires actual provider bodies and matching receipts. Progress requires
finite execution of the co-installed bodies, including at callback sites.
ABI integer chunks ignore the upper bits of 32-bit values. Addresses,
memory contents and permissions must satisfy the chosen representation.
[x86 Lir execution proofs](../../Silmaril/Machine/X86/Lir/Behaviour/Defs.lean)

x86 TVIR models read-only memory and byte output. Bir9 provides checked
symbolic lifting for covered instruction listings. Decompile certificates
support kernel proofs of fetch and retirement for their instruction
profile. These can supply local evidence. The existing Lir backend proof
covers its own compiler, ISA and exhaustion profile. Link function specs
and function contracts give additional ABI, image and safety infrastructure.
Each build still needs a proof for this execution boundary, including target
progress, actual imports, and receipt and effect adequacy. Native
instructions and provider code must fall within the `Str9FsXN` execution
profile. A build with unsupported instructions or providers that execute
syscalls needs a further semantics argument. The interface preserves ordered provider receipts and ordered semantic events. A single
physical trace interleaving ordinary instructions, provider calls and C
action events would require additional observation evidence.
[x86 TVIR](../../Silmaril/X86/TVIR/Core.lean) ·
[Bir9](../../Silmaril/X86/Bir9/Thms.lean) ·
[Decompile certificates](../../Silmaril/X86/Decompile/Cert.lean) ·
[Link function specs](../../Silmaril/X86/Link/FnSpec/Defs.lean) ·
[Function contracts](../../Silmaril/X86/FnContract/Defs.lean)

## SQLite and the syntax API

`StandaloneValidation.sound` delivers `ValidStandaloneCompilation` at the
pinned default standalone build profile. It uses
`Tables.FromSource`, `Tables.PackedAgrees` and `Artifact.Bound` for the
source digest, normalized and packed tables, ET_REL bytes and digest,
symbol addresses, relocation, ownership and all six exports.
`Artifact.InExecutable` is available to bind the selected object and
import valuation to a particular linked executable.
`Semantics.grammar_artifact_independent` checks that changing only the
native artifact leaves the canonical grammar contract equal.
[SQLite validation theorems](../../Silmaril/Machine/SQLite/Parser/Lemon/Validation/Thms.lean) ·
[Default standalone profile](sqlite-lemon-x86.md)

1. A single admitted push yields the actual first-return event and
   allocator traces, the next represented live parser, and the SysV
   return. The same method rule covers allocation failure, teardown,
   fallback, and the growable-stack paths.
2. `Driver.runs` sequences real caller preparations and returns.
   Its invariant covers the remaining calls, including representation,
   input rights, and ownership after each return. `Driver.pushRequests`
   explicitly schedules each token and one EOF. Clients establish the
   next-entry invariant, including any decision to stop after a
   nonshift. This is an API sequencing theorem for supplied tokens.
3. `InlineSyntax.source_accepted_of_runs` constructs the exact source
   acceptance report for an observed clean stream.
   `InlineSyntax.grammar_of_runs` applies the pinned grammar theorem to it. The per-call `InlineSyntax.push`
   hypothesis relates the actual token and abstract parser/action
   observations to a bounded return of the pinned source table at the
   inline capacity of 50 entries including the sentinel. The proof
   composes these witnesses in order, checks a shift for each token and
   acceptance at EOF, and gives the grammar derivation with the same
   syntax trace and original token yield. The premises require inline
   representation across the calls, no allocator calls, no overflow,
   the syntax action abstraction, and a per-call source fuel bound.
   Full growable runs, overflow, concrete C action and AST semantics,
   tokenization, the synthetic semicolon, and the higher-level SQL
   driver need further evidence. [#6076](https://github.com/hiloopai/silmaril-lean/pull/6076)

SQLite still needs a canonical Lir program and proof, a native
validation witness for each build, and a concrete `InlineSyntax` instance
for its C actions. The small fixture executes a real Lir provider call
and shows that a trap satisfies a universal claim over returns while
failing the method contract.
[Fixture](../../Silmaril/Machine/CBackend/Lir/Bag/Checks.lean)

## Reproduce

```sh
lake build --wfail +Silmaril.Machine.CBackend.Lir.Bag.Checks \
  +Silmaril.Machine.Lemon.Compilation.Driver.Thms \
  +Silmaril.Machine.SQLite.Parser.Lemon.Thms \
  +Silmaril.Machine.SQLite.Parser.Lemon.Validation.Thms
lake env lean -DwarningAsError=true tests/formats/sqlite-lemon/ValidationAudit.lean
make sqlite-lemon-check
```
