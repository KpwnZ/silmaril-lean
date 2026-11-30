# Rust 2024 extern-block parser foundation

`Grammar.parseExternBlockPrefix` consumes one brace-delimited `unsafe extern`
block from grouped source tokens. It returns an `ExternBlock` and the original
following siblings. The block records half-open UTF-8 spans for `unsafe`,
`extern`, the optional ABI and both braces. Member spans run from the written
safety qualifier or declaration keyword through the semicolon. A missing
child token is diagnosed at the start of the relevant closing delimiter.

The optional ABI accepts unsuffixed ordinary and raw Rust string tokens,
including `"C"`, escaped spellings and unknown ABI names. `ExternAbi.spelling`
includes the quotes, escapes and raw delimiters exactly as written. With the
lexer’s token guarantees, a final quote or raw delimiter hash distinguishes
an unsuffixed token from one followed by an identifier suffix. ABI decoding,
defaults, and name and target validation are outside this API.

Each member admits an optional unraw `safe` or `unsafe` before `fn` or
`static`. An omitted qualifier is represented by `none`. The shared
identifier parser still accepts `safe` as a name and records raw names
such as `r#safe`. Functions reuse the associated-function header parser
for nongeneric signatures with named parameters and an optional return
type. The inherited duplicate-parameter-name check still applies. Mutable
parameter bindings, wildcard parameters, receivers, variadics, generics,
and `where` clauses are outside the fragment. Function bodies and static
initializers are rejected. Statics accept `static [mut] name: Ty;`, using
the same type grammar as functions. Members accept outer attributes and
outer doc comments through `ItemSequence.parseOuterAttrs`. Inner attributes,
member visibility, foreign macros, and foreign types are deferred.

## Pinned grammar and diagnostics

The external-block production shows `unsafe` as syntactically optional and
requires it semantically in Edition 2024. It also describes bodyless function
and initializer-free static declarations. The function production supplies
`Abi` as an ordinary or raw string literal. This parser selects the Edition
2024 declaration fragment at admission. [External blocks](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/external-blocks.md) · [Functions](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/functions.md)

The following results were checked with rustc 1.85.0
(`4d91de4e48198da2e33413efdcd9cd2cc0c46688`), targeting
`x86_64-unknown-linux-gnu`. Save each probe as `probe.rs` and run these commands.
The second command includes expansion and early checks, such as name resolution
and AST validation. Metadata emission also runs later analysis. None of the
commands links a library or runs a foreign call. [rustc 1.85.0 source](https://github.com/rust-lang/rust/tree/4d91de4e48198da2e33413efdcd9cd2cc0c46688)

```sh
RUSTC_BOOTSTRAP=1 rustc +1.85.0 --edition=2024 --crate-type=lib -Zparse-crate-root-only probe.rs
RUSTC_BOOTSTRAP=1 rustc +1.85.0 --edition=2024 --crate-type=lib -Zno-analysis probe.rs
rustc +1.85.0 --edition=2024 --crate-type=lib --emit=metadata probe.rs
```

| Probe | Root parse only | Later result |
| --- | --- | --- |
| `unsafe extern { safe fn f(x: u8); unsafe static mut X: u8; }` | Accepts | Accepts through metadata |
| `unsafe extern { safe static mut X: u8; }` | Accepts | Accepts through metadata |
| `unsafe extern r##"C"## {}` or `unsafe extern "\x43" {}` | Accepts | Accepts through metadata |
| `unsafe extern "x-unknown" {}` | Accepts | Metadata rejects the ABI (E0703) |
| `unsafe extern "C"suffix {}` or `unsafe extern b"C" {}` | Rejects | String suffix or non-string ABI diagnostic |
| `extern "C" {}` | Accepts | Early checks require `unsafe` |
| `unsafe extern { fn f() {} }` or `unsafe extern { static X: u8 = 0; }` | Accepts | Early checks reject the body or initializer |
| `unsafe extern { fn f() }` | Rejects | Missing terminator |
| `unsafe extern { fn f(mut x: u8); }` | Accepts | Early checks reject a parameter pattern (E0130) |
| `unsafe extern { fn f(x: Unknown); }` | Accepts | Name resolution reports the missing type (E0412) |
| `#![deny(improper_ctypes)] unsafe extern { fn f(x: String); }` | Accepts | Metadata rejects the FFI type |
| `unsafe extern { r#safe fn f(); }` | Rejects | Parser expects a macro path continuation |
| `safe fn f() {}` | Accepts | Early checks reject the qualifier outside an unsafe extern block |
| `pub unsafe extern { fn f(); }` | Accepts | Early checks reject block visibility (E0449) |
| `mod m { unsafe extern { pub(super) safe fn f(); } }` | Accepts | Accepts through metadata |
| `fn outer() { unsafe extern { fn f(); } }` | Accepts | Accepts through metadata |
| `trait T { unsafe extern {} }` or `struct T; impl T { unsafe extern {} }` | Rejects | Parser rejects trait/impl placement |

Lean diagnostics describe the admitted fragment. In particular, the shared
signature parser can report an error inside a function body before the extern
parser rejects a recognized body at its brace span. Foreign safety, FFI type
checks, visibility validation, symbol linkage and lowering are outside the
standalone parser.

## Frontend integration

`Frontend.parseItemFile` and `Grammar.parseItemPrefix` expose
`Item.externBlock` at file scope and in inline modules. The common dispatcher
consumes item decoration, then delegates the exact unraw `unsafe extern`
header to `Grammar.parseExternBlockPrefix`. A following `fn`, with or without
an intervening ABI token, selects the unsupported extern-function diagnostic.
The standalone parser diagnoses malformed ABI tokens and missing braces at
their original offsets. A brace group directly after bare `extern` or its ABI
token yields an explicit missing-`unsafe` diagnostic. Raw spellings, macro
paths and `safe` as an ordinary identifier retain their existing dispatch.

The resulting `Decorated Item` keeps outer attributes and normalized doc
comments in source order. `Item.span` projects `ExternBlock.span`, from
`unsafe` through the closing brace. The prefix parser returns every following
sibling unchanged, and the file and module parsers continue from that suffix.

The common visibility parser diagnoses malformed restrictions. Syntactically
valid `pub`, `pub(crate)`, `pub(self)`, `pub(super)` and `pub(in …)` on an
extern block are rejected at the complete visibility span. In Rust 1.85.0
Edition 2024, the root parse accepts all five forms, and `-Zno-analysis`
reports E0449. The pinned Reference places `Visibility` on external members
in the grammar. Member forms such as `pub safe fn f();` pass early checks.
[External blocks](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/external-blocks.md)
· [Visibility and privacy](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/visibility-and-privacy.md)
· [rustc AST validation](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_ast_passes/src/ast_validation.rs#L953-L968)

| Additional probe | Root parse only | `-Zno-analysis` |
| --- | --- | --- |
| `pub(crate) unsafe extern {}` | Accepts | E0449 |
| `mod m { pub(self) unsafe extern {} }` | Accepts | E0449 |
| `mod m { pub(super) unsafe extern {} }` | Accepts | E0449 |
| `mod m { pub(in crate::m) unsafe extern {} }` | Accepts | E0449 |
| `pub(foo) unsafe extern {}` | E0704 | E0704 and E0449 after recovery |
| `unsafe extern { pub safe fn f(); }` | Accepts | Accepts |
| `unsafe extern { safe pub fn f(); }` | Rejects | Rejects |
| `unsafe extern fn f() {}` or `unsafe extern "C" fn f() {}` | Accepts | Accepts |
| `fn safe(r#safe: u8) {}` | Accepts | Accepts |

The integration keeps the standalone member fragment. Foreign member
visibility, block inner attributes, foreign macros and types, wildcard and
pattern parameters, variadics, generic signatures and `where` clauses remain
deferred. Extern functions, extern crate declarations and items in function
bodies are outside the shared item frontend. The integration is source syntax
only. ABI decoding and validation, type and safety checks, linkage and semantic
lowering are outside the contract. The legacy `File` and `AttributedFile`
frontends and the Borrow and Cell lowerers retain their existing admission.

Run the standalone and shared frontend regressions together.

```sh
lake build --wfail +Silmaril.Languages.Rust.Grammar.ExternBlockChecks \
  +Silmaril.Languages.Rust.Frontend.ExternBlockChecks
```
