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

After consuming shared outer item decoration, the file and inline-module
dispatcher can recognize the unraw `unsafe extern` header followed by an
optional ABI token and a brace group, then call `parseExternBlockPrefix` on
that undecorated prefix. Wrap the result in a new `Item` variant and use
`ExternBlock.span` for its span. Brace lookahead distinguishes blocks from
`unsafe extern fn` or `unsafe extern "C" fn`. The returned suffix can go
directly to the existing item sequence. A subsequent member-decoration
extension can use the shared visibility parser after the outer attributes.

Run the standalone grouped-token regressions with:

```sh
lake build --wfail +Silmaril.Languages.Rust.Grammar.ExternBlockChecks
```
