# Rust syntax coverage and specification boundary (v1)

The baseline is `main` at `119a3ae3f7d40bae31c9d871c77bb18e608db8bf`
(2026-11-30). This document tracks coverage for the Rust 2024 source-syntax
lane in `hiloopai/silmaril-lean` across four distinct layers—raw lexing,
balanced token trees, surface grammar, and `syn`-style AST carriers—grounded
in pinned upstream artifacts and empirical probes.
[Main snapshot](https://github.com/hiloopai/silmaril-lean/tree/119a3ae3f7d40bae31c9d871c77bb18e608db8bf)

**Scope and architectural boundaries.** This lane owns pure Rust source
syntax under `Silmaril.Languages.Rust.{Source,Token,Attribute,Grammar,Frontend,Syntax}`
(in the `Languages` region; see [regions.toml](../../regions.toml)). It is
strictly source-only and independent of operational semantics (such as
`Silmaril.Semantics.Rust.*`; see
[rust-semantics-coverage.md](rust-semantics-coverage.md)) and independent of
any target IR (SSA, RVSDG, MLIR, Wasm, X86, or the RVSDG action-script fixture
in `Silmaril.Languages.Rust.ActionScript.Defs`). Downstream semantic or
lowering lanes may import the syntax carriers; the syntax lane does not import
them, and the syntax increments below make no `BorrowLowering` or
`CellLowering` semantics changes.

Explicit exclusions of the current `rust2024V1` surface:
- **Source-only, no macro expansion or macro hygiene:** standalone unexpanded
  macro invocations (`path!(...)`) are parsed in `Frontend.Macro` with exact
  grouped token payloads, but `Item`/`Stmt`/`Expr` macro placement,
  `macro_rules!` definitions and expansion, proc-macro execution, invisible
  `Delimiter::None` groups, and `rustc` `SyntaxContext` / `proc_macro::Span`
  hygiene methods remain outside the fragment or non-goals.
- **Expression, path, literal, and live-syntax limits:** field access, general
  binary operators, control-flow expressions, and literal AST nodes beyond
  unsuffixed decimal `Expr.natLit` (including ordinary and raw string AST nodes;
  strings exist only as `Token.Leaf.literal` tokens) remain outside the AST
  fragment. Multi-segment identifier paths (`a::b::C`) are parsed as unresolved
  `Ty.multiPath` / `Expr.multiPath` while single-identifier paths preserve
  `Ty.path` / `Expr.path`, and method calls preserve the receiver and other
  written syntax for later method lookup, receiver adjustment, and lowering.
  Root (`::...`), keyword (`crate`/`self`/`super`/`Self`), and qualified
  (`<T as Trait>::Item`) paths are excluded by the general `Expr`/`Ty` parser
  (whereas shared `SimplePath`—used by attributes, standalone macro invocations,
  and simple `use` declarations—admits optional leading `::` and
  `crate`/`self`/`super`, excluding `Self`, `$crate`, and generic arguments).
  All parsing records written live syntax only: no name, type, method, import,
  or visibility-scope resolution, no import normalization, no duplicate-name
  checks on new struct/use items or fields, and no `#[cfg]` or attribute
  evaluation is performed. Legacy `File`, `FnItem`, `AttributedFile`,
  `AttributedFnItem`, and their direct/wrapper parser entry points retain their
  existing contracts unchanged.
- **No claim of `rustc` or crate API parity:** nothing in this document claims
  equivalence with `rustc`'s lexer/parser or Rust crate API parity with `syn`
  or `proc_macro`. Rows below move from **Planned** to **Carrier fragment**,
  **Implemented (fragment)**, or **Checked (scoped)** only when backed by
  landed Lean modules, regressions, or kernel-checked theorems on `main`, and
  any restricted theorem scope is stated explicitly.

## Pinned upstream references

| Artifact | Exact pin | Role in this specification |
| --- | --- | --- |
| The Rust Reference (shipped with Rust 1.85.0) | [`rust-lang/reference` commit `b05d56e8dfab65ac842b898ccdac5cd61c163556`](https://github.com/rust-lang/reference/tree/b05d56e8dfab65ac842b898ccdac5cd61c163556) (2025-02-14, the `src/doc/reference` submodule pinned by `rust-lang/rust` tag `1.85.0`) | Authoritative surface lexical structure, edition 2024 keywords/tokens, and grammar productions. |
| Rust 1.85.0 / Edition 2024 & `proc_macro` API | [`rust-lang/rust` tag `1.85.0`](https://github.com/rust-lang/rust/tree/1.85.0), commit `4d91de4e48198da2e33413efdcd9cd2cc0c46688` (2025-02-17): [`library/proc_macro/src/lib.rs`](https://github.com/rust-lang/rust/blob/1.85.0/library/proc_macro/src/lib.rs), [`compiler/rustc_lexer/src/lib.rs`](https://github.com/rust-lang/rust/blob/1.85.0/compiler/rustc_lexer/src/lib.rs) | Defines the stable Rust 1.85.0 `proc_macro` token-tree model (`TokenTree`, `Group`, `Ident`, `Punct`, `Literal`, `Delimiter`, `Spacing`, stable `Span` methods) and serves as the empirical Edition 2024 compiler probe. |
| `syn` 2.0.98 | [`dtolnay/syn` tag `2.0.98`](https://github.com/dtolnay/syn/tree/2.0.98), commit `71f3808e0dba5a9dc8255ecc1c63a5da8b61b3e4` (2025-02-02) | Design reference for the typed, syn-style AST layer (`File`, `Item`, `Expr`, `Stmt`, `Pat`, `Type`, `Generics`, `Attribute`, `Path`, `Lit`, `Macro`) and empirical divergence oracle (not an API parity target). |

## Status legend

| Status | Meaning |
| --- | --- |
| **Checked (scoped)** | Executable Lean implementation plus at least one kernel-checked theorem (`Thms.lean` / `Proofs/...`, no `sorry`, no `native_decide`) landed on `main` for a **named, restricted property** (for example, lossless raw-text reconstruction or assignment-spine right-association). Does **not** imply full lexer/parser soundness, completeness, or round-trip equivalence. |
| **Implemented (fragment)** | Executable Lean pass (lexer, grouper, parser, or printer) landed on `main` for a scoped fragment with kernel-checked `rfl`/`#guard` regressions, without general theorems yet. |
| **Carrier fragment** | Pure Lean data types, contracts, and hand-built fixtures/`rfl` checks landed on `main` for a scoped fragment; executable scanning/grouping/parsing for that row is not yet landed (or the row tracks AST carrier coverage only). |
| **Planned** | Specified in this roadmap; no Lean carrier or executable pass landed on `main` yet. |
| **Non-goal** | Explicitly excluded from the pure syntax lane (e.g., macro expansion, compiler-private hygiene, `rustc`/`syn` runtime API parity). |

## Landed baseline on `main`

Thirteen Rust 2024 source-syntax increments have landed on `main` (all verified
on exact PR heads under `CI`):

- **PR [`#5715`](https://github.com/hiloopai/silmaril-lean/pull/5715)** (*Define a Rust 2024 source syntax fragment*): head `344fb756704c6ce4049aae3e93cc3338cd14199b`, merged to `main` at [`61c2a39d66629e5b032520f56af29e9b6bfd85a2`](https://github.com/hiloopai/silmaril-lean/commit/61c2a39d66629e5b032520f56af29e9b6bfd85a2) (2026-11-30); exact-head CI run [`46373270082`](https://github.com/hiloopai/silmaril-lean/actions/runs/46373270082). Landed `Source/Defs`, `Token/Defs`, and `Syntax/{Defs,Fixtures,Checks}`.
- **PR [`#5742`](https://github.com/hiloopai/silmaril-lean/pull/5742)** (*Scan and group the Rust 2024 source token fragment*): head `f2fa659861f065620ffbe2438e504c378dd04d12`, merged to `main` at [`0ba39c87ea1d70195c256a8b633789fb1a2b576b`](https://github.com/hiloopai/silmaril-lean/commit/0ba39c87ea1d70195c256a8b633789fb1a2b576b) (2026-11-30); exact-head CI run [`46374727210`](https://github.com/hiloopai/silmaril-lean/actions/runs/46374727210). Landed `Token/{Lex,Group,Thms,Checks}` and `Proofs/Languages/Rust/Token/Lex`.
- **PR [`#5747`](https://github.com/hiloopai/silmaril-lean/pull/5747)** (*Parse the Rust 2024 v1 token grammar*): head `667ddff80ef86b72555b5d3ef315f0b3d219c6f5`, merged to `main` at [`6a93129490da312ce44e046c017ec1728519edd3`](https://github.com/hiloopai/silmaril-lean/commit/6a93129490da312ce44e046c017ec1728519edd3) (2026-11-30); exact-head CI run [`46374965803`](https://github.com/hiloopai/silmaril-lean/actions/runs/46374965803). Landed `Grammar/{Rules,Parser,Defs,Thms,Checks}` and `Proofs/Languages/Rust/Grammar/Assignment`.
- **PR [`#5764`](https://github.com/hiloopai/silmaril-lean/pull/5764)** (*Compose the Rust 2024 v1 source frontend*): head `16d38e37714296e9c9dbb466c054ef1327420d54`, merged to `main` at [`c99ed56dc245740a029d601bd251e4aa612a890e`](https://github.com/hiloopai/silmaril-lean/commit/c99ed56dc245740a029d601bd251e4aa612a890e) (2026-11-30); exact-head CI run [`46375966675`](https://github.com/hiloopai/silmaril-lean/actions/runs/46375966675). Landed `Frontend/{Defs,Checks}` composing `lex`, `group`, and `Grammar.{parseFile,parseExpr}` with kernel-checked `cbv` source-to-AST and diagnostic regressions.
- **PR [`#5787`](https://github.com/hiloopai/silmaril-lean/pull/5787)** (*Parse source-faithful Rust method calls*): head `ed80c1d288e259d3ad8a6861821c768779869f65`, merged to `main` at [`32e38024f0189ea5869d5c07480f2b575cb181da`](https://github.com/hiloopai/silmaril-lean/commit/32e38024f0189ea5869d5c07480f2b575cb181da) (2026-11-30); exact-head CI run [`46377775283`](https://github.com/hiloopai/silmaril-lean/actions/runs/46377775283). Landed `Expr.methodCall`, postfix method-call parsing, and source-level `Frontend/Checks` regressions.
- **PR [`#5795`](https://github.com/hiloopai/silmaril-lean/pull/5795)** (*Verify Rust function type-parameter parser correspondence*): head `8e5dd5cc6efbf93a0d7bb2839ce78218f90ddb13`, merged to `main` at [`64743b0d209709bfd1e4ec3747709305f0324f5a`](https://github.com/hiloopai/silmaril-lean/commit/64743b0d209709bfd1e4ec3747709305f0324f5a) (2026-11-30); exact-head CI run [`46378063314`](https://github.com/hiloopai/silmaril-lean/actions/runs/46378063314). Landed `Grammar/FnTypeParams`, `Proofs/Languages/Rust/Grammar/FnTypeParams`, and `Grammar.Thms.parseFnTypeParams_{sound,complete}`.
- **PR [`#5816`](https://github.com/hiloopai/silmaril-lean/pull/5816)** (*Parse source-faithful Rust 2024 attributes*): head `c2855ce4e3a75c5bc6884bfee3563281f03f1ce8`, merged to `main` at [`5c696251b39de172ebe3b51af471bc61ef64a912`](https://github.com/hiloopai/silmaril-lean/commit/5c696251b39de172ebe3b51af471bc61ef64a912) (2026-11-30); exact-head CI run [`46379880529`](https://github.com/hiloopai/silmaril-lean/actions/runs/46379880529). Landed `Attribute/Defs`, `Grammar/{Attribute,AttributedFile}`, `Grammar.parseFnPrefix`, `Frontend.parseAttributedFile`, and `Frontend/AttributeChecks` while keeping plain `File` and `FnItem` unchanged.
- **PR [`#5827`](https://github.com/hiloopai/silmaril-lean/pull/5827)** (*Scan Rust strings and project doc comments as attributes*): head `f89596d4e4bd299deaddbb05ff89fc8f7965de0b`, merged to `main` at [`bd095b10f9ea97d8bc332256f18ac6880f14813c`](https://github.com/hiloopai/silmaril-lean/commit/bd095b10f9ea97d8bc332256f18ac6880f14813c) (2026-11-30); exact-head CI run [`46380333502`](https://github.com/hiloopai/silmaril-lean/actions/runs/46380333502). Landed `LiteralKind.string`, ordinary string lexing, doc-comment-to-attribute projection in `Token/Group`, `Token/PrivacyChecks`, and `Token/Checks` regressions.
- **PR [`#5818`](https://github.com/hiloopai/silmaril-lean/pull/5818)** (*Parse multi-segment Rust expression and type paths*): head `7b6fcf298a28c5cd034469eade50e6d2e21ab550`, merged to `main` at [`ad384d1368f6fee34c579ba072d98f52ec1e3607`](https://github.com/hiloopai/silmaril-lean/commit/ad384d1368f6fee34c579ba072d98f52ec1e3607) (2026-11-30); exact-head CI run [`46381086474`](https://github.com/hiloopai/silmaril-lean/actions/runs/46381086474). Landed `MultiSegmentPath` (`Ty.multiPath`, `Expr.multiPath`) preserving single-identifier `Ty.path`/`Expr.path` compatibility, multi-segment path parsing in `Grammar/Parser`, and `Frontend/PathChecks`.
- **PR [`#5853`](https://github.com/hiloopai/silmaril-lean/pull/5853)** (*Check Rust doc attributes through the source frontend*): head `dc825023e0e9a0a769274206efec946fab71c259`, merged to `main` at [`5f2719b41cebf03b118e7c9efd812394b5f2d377`](https://github.com/hiloopai/silmaril-lean/commit/5f2719b41cebf03b118e7c9efd812394b5f2d377) (2026-11-30); exact-head CI run [`46382226036`](https://github.com/hiloopai/silmaril-lean/actions/runs/46382226036). Extended `Frontend/AttributeChecks` with end-to-end `cbv` regressions for all four doc-comment forms (`//!`, `/*! ... */`, `///`, `/** ... */`), file-leading inner and per-free-`fn` outer attachment with UTF-8 whole-comment source ranges, explicit `#[doc = "é\u{41}"]` string spelling and span, misplaced inner doc-comment diagnostic (`.parse`/`.unsupported`), and plain `parseFile` rejection of doc comments (`.parse`/`.expected`).
- **PR [`#5898`](https://github.com/hiloopai/silmaril-lean/pull/5898)** (*C3: lex unsuffixed Rust raw strings*): head `56061601da792b2eaed2aed616fce00a368a6251`, merged to `main` at [`42947738bbaefcb0e6312540e3394b02189eefef`](https://github.com/hiloopai/silmaril-lean/commit/42947738bbaefcb0e6312540e3394b02189eefef) (2026-11-30); exact-head CI run [`46385313468`](https://github.com/hiloopai/silmaril-lean/actions/runs/46385313468). Landed `LiteralKind.rawString` in `Token/Defs`, unsuffixed raw-string lexing (`0`–`255` opening hashes) in `Token/Lex`, and raw-string regressions in `Token/Checks`.
- **PR [`#5901`](https://github.com/hiloopai/silmaril-lean/pull/5901)** (*Parse unexpanded Rust 2024 macro invocations*): head `4220a1c106d7fe1e85b8abccf230cc022c7c548b`, merged to `main` at [`29a1a62ab7d70147dac8d1e247e093e8f7772c7d`](https://github.com/hiloopai/silmaril-lean/commit/29a1a62ab7d70147dac8d1e247e093e8f7772c7d) (2026-11-30); exact-head CI run [`46385440979`](https://github.com/hiloopai/silmaril-lean/actions/runs/46385440979). Landed shared `Grammar/SimplePath` (`SimplePath`, `parseSimplePathPrefix`, reused by `Grammar/Attribute`), standalone unexpanded macro invocation parsing in `Frontend/Macro` (`MacroPayload`, `MacroInvocation`, `parseMacroInvocationPrefix`, `parseMacroInvocation`), and `Frontend/MacroChecks`.
- **PR [`#5907`](https://github.com/hiloopai/silmaril-lean/pull/5907)** (*Parse decorated Rust structs and simple use items*): head `3d69885d5571c30a520a2de37419f5592e274ad3`, merged to `main` at [`9fa194367fc82d325de340b1b7595f9c007c7640`](https://github.com/hiloopai/silmaril-lean/commit/9fa194367fc82d325de340b1b7595f9c007c7640) (2026-11-30); exact-head CI run [`46386572397`](https://github.com/hiloopai/silmaril-lean/actions/runs/46386572397). Landed `Syntax/Items` (`Item`, `ItemFile`, `StructItem`, `UseItem`, `Visibility`, `ItemDecoration`, `Decorated`), `Grammar/Visibility/{Defs,Thms}` and `Proofs/Languages/Rust/Grammar/Visibility` (inductive `VisibilityPrefix` soundness/completeness), shared `Grammar/ItemSequence`, `Grammar.{parseIdentPrefix,parseTyPrefix}`, `Grammar/Items`, `Frontend/{Items,ItemChecks}`, and [rust-general-items.md](rust-general-items.md).

| Module | Landed surface on `main` | Admitted restrictions & what is not yet present |
| --- | --- | --- |
| [`Silmaril/Languages/Rust/Source/Defs.lean`](../../Silmaril/Languages/Rust/Source/Defs.lean) | `Profile.rust2024V1`, UTF-8 byte `Span`, `Phase` (`lex \| group \| parse`), `ErrorCode`, `Diagnostic`. | Multi-edition profiles beyond `rust2024V1`, line/column tables, multi-file source maps. |
| [`Silmaril/Languages/Rust/Token/Defs.lean`](../../Silmaril/Languages/Rust/Token/Defs.lean) | Raw layer (`LiteralKind.{string, rawString}`, `RawKind`, `Lexeme`, private-ctor `RawStream`) and token-tree layer (`Delimiter`, `Spacing`, `Leaf.{word, decimal, literal, punct}`, `TokenTree`, `TokenTree.span`, private-ctor `TokenStream`). Documents overlapping whole-comment spans for generated doc tokens. | Byte/C-string, char, float, and suffixed-number literal carriers; invisible `Delimiter.none` (non-goal). |
| [`Silmaril/Languages/Rust/Token/Lex.lean`](../../Silmaril/Languages/Rust/Token/Lex.lean) | `lex : String → Except Diagnostic RawStream` (private producer of `RawStream`). Admits Rust `Pattern_White_Space` (ASCII 9–13, 32, U+0085, U+200E, U+200F, U+2028, U+2029), `//` line comments, nested `/* ... */` block comments, all four doc comment forms (`///`, `//!`, `/**`, `/*!`; with `////`, `/**/`, `/***`, `/*** x */` ordinary), ASCII words and valid `r#ident`, ordinary ASCII lifetimes (`'a`, `'static`, `'_`), unsuffixed decimal integers with `_` separators (disambiguating `1..=2` and `0.field`), unsuffixed ordinary `"..."` strings (direct Unicode, line breaks, quote/ASCII `\x00`–`\x7f` and Unicode scalar `\u{...}` escapes, backslash-newline continuations, preserving raw spelling and CRLF), unsuffixed raw strings (`r"..."`, `r#"..."#`, ..., `0`–`255` opening hashes, closing at the first `"` followed by that many `#` while leaving extra `#` for subsequent input, literal backslashes, Unicode/controls except isolated CR, retaining quotes, hash markers, and CRLF), single-char punct (`+-*/%^!&\|=<>@.,;:#$?~`), and `()/{}/[]`. | Rejects as `.unsupported`: UTF-8 BOM (`U+FEFF`), `#!` shebangs (when not followed by trivia + `[`), non-ASCII identifiers/lifetimes/tokens (including non-ASCII token starts after strings such as `r"x"λ`), raw lifetimes (`'r#...`), ordinary/raw string suffixes (`"s"suffix`, `r#"é"#suffix_1`), char/byte/byte-string/raw-byte-string/C-string/raw-C-string literals, hex/octal/binary/float/suffixed numbers, reserved identifier/lifetime prefixes (`word#`, `word"`, `word'`, `'a#`), and Rust 2024 reserved guards (`##`, `#"..."`, including extra closing `#` such as `r#"x"###`). Rejects as `.invalidLexeme`: isolated CR in ordinary/raw strings (including continuation whitespace) or doc comments, invalid/unterminated string escapes or ordinary/raw strings, raw strings with `>255` opening hashes or missing `"` after opening hashes (`r##tag`), `r#`, `r#_`, `r#crate`, `r#self`, `r#Self`, `r#super`, `r#0`, bare `'`, and unrecognized ASCII chars (e.g., `` ` ``). Retains CRLF verbatim. |
| [`Silmaril/Languages/Rust/Token/Group.lean`](../../Silmaril/Languages/Rust/Token/Group.lean) | `group : RawStream → Except Diagnostic TokenStream` (private producer of `TokenStream`). Drops ordinary whitespace/line/block comments, passes `.literal .string` and `.literal .rawString` leaves through verbatim, balances `()`/`{}`/`[]` with `unexpectedClose`/`mismatchedClose`/`unclosedGroup` (recording opener `relatedSpan`), computes `Punct` `joint`/`alone` spacing from raw byte adjacency *before* projecting lifetimes (`'a` → `Punct '\'' .joint` + `word "a"`, so `&` in `&'a` is `.alone`), and projects all four doc-comment forms (`///`/`/**` outer, `//!`/`/*!` inner) to `# [ doc = "..." ]` / `# ! [ doc = "..." ]` with `.alone` generated punctuation, overlapping whole-comment spans on every generated token and bracket endpoint, CRLF→LF normalization, and deterministic ordinary string escaping (`"`, `\`, `\n`, `\t`, `\0`). | No `group` theorem module yet (and no grouped losslessness theorem: grouping intentionally drops ordinary trivia and synthesizes doc-attribute tokens). |
| [`Silmaril/Languages/Rust/Token/Thms.lean`](../../Silmaril/Languages/Rust/Token/Thms.lean) & [`Silmaril/Proofs/Languages/Rust/Token/Lex.lean`](../../Silmaril/Proofs/Languages/Rust/Token/Lex.lean) | Kernel-checked theorem `lex_lossless`: `lex source = .ok raw → String.join (raw.lexemes.map Lexeme.text) = source ∧ raw.eofByte = source.utf8ByteSize`. | **Restricted theorem scope:** proves raw lexical spelling reconstruction and `eofByte` equality for `lex` only (including ordinary and raw strings)—not grouped `TokenStream` reconstruction or `rustc_lexer` equivalence. Does not prove span contiguity/monotonicity, UTF-8 boundary alignment, maximal munch, or `group` balance/spacing/doc-projection invariants. |
| [`Silmaril/Languages/Rust/Token/Checks.lean`](../../Silmaril/Languages/Rust/Token/Checks.lean) & [`PrivacyChecks.lean`](../../Silmaril/Languages/Rust/Token/PrivacyChecks.lean) | `#guard_msgs` privacy checks (`RawStream.mk`, `TokenStream.mk` inaccessible) plus `#guard` and `cbv` regressions for `lex`, `(lex source).bind group`, ordinary strings, raw strings (`0`–`255` hashes, `256`-hash rejection, literal backslashes, embedded delimiters/comments, CRLF, isolated CR, extra closing hashes, suffixes), and all four doc-comment forms. | Automated differential oracle against `rustc 1.85.0`. |
| [`Silmaril/Languages/Rust/Attribute/Defs.lean`](../../Silmaril/Languages/Rust/Attribute/Defs.lean) | Source attribute AST carriers (`AttributeStyle`, `AttributePathSegment`, `AttributePath`, `AttributeInput.{bare, delimited, equals}`, `AttributeUnsafe`, `Attribute`) with opaque grouped-token payloads preserving spans and spacing. | Semantic interpretation of attribute payloads (e.g., `cfg`, `doc`, `repr`, `derive`); `$crate` macro path segment. |
| [`Silmaril/Languages/Rust/Grammar/SimplePath.lean`](../../Silmaril/Languages/Rust/Grammar/SimplePath.lean) | Shared `SimplePathSegment`, `SimplePathStep`, `SimplePath`, and `Grammar.parseSimplePathPrefix` (optional leading `::`, identifier or `crate`/`self`/`super` segments, joint `::` separators, preserving `r#` spelling and spans). Reused by `Grammar.Attribute` (projected into unchanged `AttributePath`), `Frontend.Macro`, and `Grammar.Items` (`use` paths). | Rejects `Self`, `$crate`, reserved keywords (incl. bare `gen`), generic arguments, and spaced `: :`; no name or import resolution. |
| [`Silmaril/Languages/Rust/Grammar/Rules.lean`](../../Silmaril/Languages/Rust/Grammar/Rules.lean), [`Parser.lean`](../../Silmaril/Languages/Rust/Grammar/Parser.lean), [`Defs.lean`](../../Silmaril/Languages/Rust/Grammar/Defs.lean), [`FnTypeParams.lean`](../../Silmaril/Languages/Rust/Grammar/FnTypeParams.lean) | `IsNonAssignment`, `RightAssociated`, `FnTypeParams`; importable entry points `Grammar.parseFile`, `Grammar.parseExpr`, `Grammar.parseFileTrees`, `Grammar.parseExprTrees`, `Grammar.parseFnPrefix`, `Grammar.parseIdentPrefix`, `Grammar.parseTyPrefix`, `Grammar.parseFnTypeParams`. Recursive descent (fuel `8 * eofByte + 16`) for files of free `fn` items, unique `<T, ...>` type params and `(mut x: Ty, ...)` params (duplicate check after stripping `r#`), joint `->` return types, `Ty` (`()`, `&['a\|'static\|'_] [mut] Ty`, single-ident `Ty.path` and multi-segment `Ty.multiPath` with direct `<...>` or turbofish `::<...>` type args per segment), `Expr` (single-ident `Expr.path` and multi-segment `Expr.multiPath` with optional `::<...>`, decimal, `()`, `(e)`, `{ block }`, postfix calls `callee(args...)` and method calls `receiver.method::<Ty>(args...)` with optional type arguments, prefix `&`/`&mut`/`*`, right-associative `=` rejecting joint `==`/`=>`), and `Stmt` (`;`, `let [mut] x [: Ty] = e;`, `e;`, optional tail). Enforces Rust 2024 strict+reserved keywords (including `gen`). | Preserves direct/single-ident `Ty.path`/`Expr.path` AST compatibility and legacy `File`/`FnItem` contracts unchanged; performs no name, method, or qualified-path resolution. Excludes (`.unsupported`) root (`::...`), keyword (`crate`/`self`/`super`/`Self`), and qualified (`<T as Trait>::Item`) paths in general `Expr`/`Ty` positions, parenthesized type-path args, and recognizable lifetime/const path args (an identifier generic argument remains type-shaped syntax). Leaves out: string/raw-string/other literal ASTs, semicolon-free block statements before another statement/tail, field access, general binary/unary operators and control flow, uninitialized/pattern/`else` `let`, item qualifiers, bounds, `where` clauses, lifetime/const params/args, raw lifetimes, raw borrows, and non-`fn` items (handled separately in `Grammar.Items`). Fuel exhaustion reports `.unsupported`. |
| [`Silmaril/Languages/Rust/Grammar/Attribute.lean`](../../Silmaril/Languages/Rust/Grammar/Attribute.lean), [`ItemSequence.lean`](../../Silmaril/Languages/Rust/Grammar/ItemSequence.lean), & [`AttributedFile.lean`](../../Silmaril/Languages/Rust/Grammar/AttributedFile.lean) | `Grammar.parseAttributePrefix` (`#[...]` / `#![...]` with optional Rust 2024 `unsafe(...)`, delegating simple-path parsing to `Grammar.SimplePath` and preserving `AttributePath`, with opaque `bare`/`delimited`/`equals` grouped-token payloads rejecting joint `==`/`=>` and empty `=`), shared `Grammar.ItemSequence.{parse, parseOuterAttrs}`, and the legacy attributed-file facade (`AttributedFnItem`, `AttributedFile`, `Grammar.parseAttributedFileTrees`, `Grammar.parseAttributedFile`) for file-leading inner attributes and per-free-`fn` outer attributes. | Legacy `File`/`FnItem`/`AttributedFile`/`AttributedFnItem` and their direct/wrapper entry points remain unchanged; inner attributes after an outer attribute or item are rejected as `.unsupported`; attributes inside parameters, signatures, blocks, or expressions are rejected; `$crate` and generic args in attribute paths are rejected; no theorem module for attribute parsing yet. |
| [`Silmaril/Languages/Rust/Grammar/Visibility/Defs.lean`](../../Silmaril/Languages/Rust/Grammar/Visibility/Defs.lean), [`Thms.lean`](../../Silmaril/Languages/Rust/Grammar/Visibility/Thms.lean), & [`Silmaril/Proofs/Languages/Rust/Grammar/Visibility.lean`](../../Silmaril/Proofs/Languages/Rust/Grammar/Visibility.lean) | Declarative `Grammar.VisibilityPrefix`, executable `Grammar.parseVisibilityPrefix` (`pub`, `pub(crate)`, `pub(self)`, `pub(super)` with per-token spans), and kernel-checked theorems `Grammar.parseVisibilityPrefix_sound` and `Grammar.parseVisibilityPrefix_complete`. | **Restricted theorem scope:** inductive soundness and completeness over grouped tokens for optional visibility only (exact written spans and exact unconsumed suffix, no fuel bound or name-resolution assumptions). A parenthesis group after `pub` commits to a restriction; `pub(in path)` and malformed restrictions report `.parse`/`.expected`. Visibility scopes remain unresolved. |
| [`Silmaril/Languages/Rust/Syntax/Items.lean`](../../Silmaril/Languages/Rust/Syntax/Items.lean) & [`Silmaril/Languages/Rust/Grammar/Items.lean`](../../Silmaril/Languages/Rust/Grammar/Items.lean) | Reusable general-item AST carriers (`VisibilityScope`, `Visibility`, `ItemDecoration`, `Decorated`, `StructField`, `StructBody.{named, unit}`, `StructItem`, `UseAliasTarget.{ident, underscore}`, `UseAlias`, `UseItem`, `Item.{fnItem, structItem, useItem}`, `Item.span`, `ItemFile`) and grouped-token parsers `Grammar.{parseItemDecorationPrefix, parseItemPrefix, parseItemFileTrees, parseItemFile}` (see [rust-general-items.md](rust-general-items.md)). | Live file-scope syntax only: no name, type, import, or visibility-scope resolution; no import normalization, duplicate-name checks on new struct/use items or fields, or `#[cfg]`/attribute evaluation. Tuple structs, struct generics/`where` clauses, `pub(in path)`, braced/glob `use`, `$crate`, macro items, and `enum`/`mod`/`impl`/`trait`/`type`/`const`/`static`/`union`/`extern` items remain outside. |
| [`Silmaril/Languages/Rust/Grammar/Thms.lean`](../../Silmaril/Languages/Rust/Grammar/Thms.lean) & [`Silmaril/Proofs/Languages/Rust/Grammar/Assignment.lean`](../../Silmaril/Proofs/Languages/Rust/Grammar/Assignment.lean), [`FnTypeParams.lean`](../../Silmaril/Proofs/Languages/Rust/Grammar/FnTypeParams.lean) | Kernel-checked theorems `Grammar.parseExprTrees_rightAssociated`, `Grammar.parseExpr_rightAssociated`, `Grammar.parseFnTypeParams_sound`, and `Grammar.parseFnTypeParams_complete`. | **Restricted theorem scope:** proves unparenthesized assignment-spine right-association for `parseExpr`/`parseExprTrees` and declarative soundness/completeness for `parseFnTypeParams` (see `RS-GRM-04`). Does not prove full parser soundness/completeness, span containment, fuel sufficiency for `parseFile`/`parseAttributedFile`/`parseItemFile`, or `rustc` equivalence. |
| [`Silmaril/Languages/Rust/Grammar/Checks.lean`](../../Silmaril/Languages/Rust/Grammar/Checks.lean) | Kernel-reduced `rfl` regressions over explicit token trees matching `Syntax.Fixtures`, multi-fn files, `fn r#gen<U,T,>(...)`, `*f(x) = y = z` precedence, and negative checks (keywords, raw idents, commas, semicolons, spaced `:`/`:`/`-`/`>`, joint `==`, duplicate params). | Explicit-tree checks only; end-to-end raw-source checks live in `Frontend/{Checks,PathChecks,AttributeChecks,MacroChecks,ItemChecks}.lean`. |
| [`Silmaril/Languages/Rust/Frontend/Defs.lean`](../../Silmaril/Languages/Rust/Frontend/Defs.lean), [`Checks.lean`](../../Silmaril/Languages/Rust/Frontend/Checks.lean), [`PathChecks.lean`](../../Silmaril/Languages/Rust/Frontend/PathChecks.lean), [`AttributeChecks.lean`](../../Silmaril/Languages/Rust/Frontend/AttributeChecks.lean) | Legacy public source-string entry points `Frontend.parseFile`, `Frontend.parseAttributedFile`, and `Frontend.parseExpr` (composing `lex`, `group`, and `Grammar.{parseFile,parseAttributedFile,parseExpr}`, unchanged in behavior). Kernel-checked `cbv` regressions cover `Syntax.Fixtures`, method-call chains/spans/malformed suffixes, multi-segment paths and single-ident compatibility (`PathChecks`), file-leading inner and per-`fn` outer attributes (`AttributeChecks`) including end-to-end doc-comment integration (all four forms/attachment with UTF-8 whole-comment ranges, explicit `#[doc = "é\u{41}"]` string spelling/span, and misplaced inner doc-comment diagnostic), UTF-8 spans, `r#gen`, and stage-preserving `.lex`/`.group`/`.parse` diagnostics. | No `Frontend/Thms.lean` yet (composition does not yet expose an end-to-end theorem beyond `Token.Thms.lex_lossless`, `Grammar.Thms.{parseExpr_rightAssociated, parseFnTypeParams_sound, parseFnTypeParams_complete}`, and `Grammar.Visibility.Thms.{parseVisibilityPrefix_sound, parseVisibilityPrefix_complete}`). |
| [`Silmaril/Languages/Rust/Frontend/Macro.lean`](../../Silmaril/Languages/Rust/Frontend/Macro.lean) & [`MacroChecks.lean`](../../Silmaril/Languages/Rust/Frontend/MacroChecks.lean) | Standalone unexpanded macro invocation carriers (`MacroPayload`, `MacroInvocation`) and entry points `Frontend.parseMacroInvocationPrefix` (preserves residual sibling trees including any `;` terminator) and `Frontend.parseMacroInvocation` (lexes, groups, and parses one complete invocation requiring EOF). `Frontend/MacroChecks` runs `cbv` regressions for UTF-8 spans, verbatim grouped payloads (preserving `$`, `=>`, adjacent `,`, doc-comment projection, and nested macro-like tokens), residual sibling preservation, and negative diagnostics (`.trailingInput` on `;`/extra tokens, `!=`, `!!`, `macro_rules! m {}`, invalid paths, group errors). | Standalone only: not integrated into `Item`, `Stmt`, or `Expr` parsers; `parseMacroInvocation` rejects trailing `;` as `.trailingInput` (terminators belong to surrounding `MacroInvocationSemi` callers); no `macro_rules!` definitions, macro expansion, or hygiene (**Non-goal**); no theorem module yet. |
| [`Silmaril/Languages/Rust/Frontend/Items.lean`](../../Silmaril/Languages/Rust/Frontend/Items.lean) & [`ItemChecks.lean`](../../Silmaril/Languages/Rust/Frontend/ItemChecks.lean) | Public raw-source general-item facade `Frontend.parseItemFile` (publicly re-exporting `Grammar.Items`; see [rust-general-items.md](rust-general-items.md)). `Frontend/ItemChecks` runs `cbv` regressions for mixed decorated files (inner/outer doc comments and attributes, `pub`/`pub(crate\|self\|super)`, named/empty/unit structs, raw-ident names/fields/aliases, simple `use` with `as ident`/`as _`, free `fn`), `Grammar.parseItemPrefix` residual-sibling checks, negative diagnostics (`pub()`, `pub(crate self)`, `pub(in crate)`, misplaced inner attrs, malformed fields/imports), and `Grammar.parseVisibilityPrefix_complete` instantiation. | Fixture-checked end-to-end; theorem coverage is scoped to `Grammar.Visibility.Thms` (`parseVisibilityPrefix_{sound,complete}`). Legacy `Frontend.{parseFile, parseAttributedFile}` remain unchanged. |
| [`Silmaril/Languages/Rust/Syntax/Defs.lean`](../../Silmaril/Languages/Rust/Syntax/Defs.lean), [`Fixtures.lean`](../../Silmaril/Languages/Rust/Syntax/Fixtures.lean), [`Checks.lean`](../../Silmaril/Languages/Rust/Syntax/Checks.lean) | Core AST carriers (`Ident`, `Lifetime`, `Mutability`, `Binder`, `PathArguments`, `PathSegment`, `PathStep`, `MultiSegmentPath`, `Ty.{path, unit, ref, multiPath}`, `Expr` incl. `methodCall` and `multiPath`, `Stmt`, `Block`, `Param`, `FnItem`, `File`), 10 hand-built AST fixtures, and `rfl` checks plus the `referenceGroup` `(&'a T)` token-tree check. | Pretty-printer, `Syntax/Thms.lean`, string/raw-string/other literal AST variants beyond `Expr.natLit`, and the remaining Rust 2024 AST variants listed in Layer 4. |

### Importable entry points and source frontend usage

Legacy `File`, `FnItem`, `AttributedFile`, and `Expr` consumers continue to
import `Silmaril.Languages.Rust.Frontend.Defs` with unchanged contracts:

```lean
import Silmaril.Languages.Rust.Frontend.Defs

open Silmaril.Languages.Rust

#check (Frontend.parseFile : String → Except Diagnostic File)
#check (Frontend.parseAttributedFile : String → Except Diagnostic AttributedFile)
#check (Frontend.parseExpr : String → Except Diagnostic Expr)
```

For general file items (decorated free `fn`, named/unit `struct`, simple `use`
with optional `as` alias, and optional visibility; see
[rust-general-items.md](rust-general-items.md)) and standalone unexpanded macro
invocations, import `Silmaril.Languages.Rust.Frontend.Items` and
`Silmaril.Languages.Rust.Frontend.Macro`:

```lean
import Silmaril.Languages.Rust.Frontend.Items
import Silmaril.Languages.Rust.Frontend.Macro

open Silmaril.Languages.Rust

#check (Frontend.parseItemFile : String → Except Diagnostic ItemFile)
#check (Grammar.parseItemFile : TokenStream → Except Diagnostic ItemFile)
#check (Grammar.parseItemFileTrees : Nat → List TokenTree → Except Diagnostic ItemFile)
#check (Grammar.parseItemPrefix :
  Nat → List TokenTree → Except Diagnostic (Decorated Item × List TokenTree))
#check (Grammar.parseItemDecorationPrefix :
  Nat → List TokenTree → Except Diagnostic (ItemDecoration × List TokenTree))
#check (Frontend.parseMacroInvocation : String → Except Diagnostic MacroInvocation)
#check (Frontend.parseMacroInvocationPrefix :
  Nat → List TokenTree → Except Diagnostic (MacroInvocation × List TokenTree))
```

For stage-level access, callers can also import:
- `Silmaril.Languages.Rust.Token.Lex` (`lex : String → Except Diagnostic RawStream`)
- `Silmaril.Languages.Rust.Token.Group` (`group : RawStream → Except Diagnostic TokenStream`)
- `Silmaril.Languages.Rust.Attribute.Defs` (`Attribute`, `AttributeStyle`, `AttributePath`, `AttributePathSegment`, `AttributeInput`, `AttributeUnsafe`)
- `Silmaril.Languages.Rust.Grammar.SimplePath` (`SimplePath`, `SimplePathSegment`, `SimplePathStep`, `Grammar.parseSimplePathPrefix`)
- `Silmaril.Languages.Rust.Grammar.Defs` (`Grammar.parseFile`, `Grammar.parseExpr`, `Grammar.parseFileTrees`, `Grammar.parseExprTrees`, `Grammar.parseFnPrefix`, `Grammar.parseIdentPrefix`, `Grammar.parseTyPrefix`, `Grammar.parseFnTypeParams`)
- `Silmaril.Languages.Rust.Grammar.Attribute` (`Grammar.parseAttributePrefix`)
- `Silmaril.Languages.Rust.Grammar.ItemSequence` (`Grammar.ItemSequence.parse`, `Grammar.ItemSequence.parseOuterAttrs`)
- `Silmaril.Languages.Rust.Grammar.AttributedFile` (`AttributedFile`, `AttributedFnItem`, `Grammar.parseAttributedFile`, `Grammar.parseAttributedFileTrees`)
- `Silmaril.Languages.Rust.Grammar.Visibility.Defs` (`Grammar.VisibilityPrefix`, `Grammar.parseVisibilityPrefix`)
- `Silmaril.Languages.Rust.Syntax.Items` (`VisibilityScope`, `Visibility`, `ItemDecoration`, `Decorated`, `StructField`, `StructBody`, `StructItem`, `UseAliasTarget`, `UseAlias`, `UseItem`, `Item`, `Item.span`, `ItemFile`)
- `Silmaril.Languages.Rust.Grammar.Items` (`Grammar.parseItemDecorationPrefix`, `Grammar.parseItemPrefix`, `Grammar.parseItemFileTrees`, `Grammar.parseItemFile`)

Public theorem headers importable without internal proof dependencies:
- `Silmaril.Languages.Rust.Token.Thms`: `Silmaril.Languages.Rust.lex_lossless`
- `Silmaril.Languages.Rust.Grammar.Thms`:
  `Silmaril.Languages.Rust.Grammar.parseExpr_rightAssociated`,
  `Silmaril.Languages.Rust.Grammar.parseExprTrees_rightAssociated`,
  `Silmaril.Languages.Rust.Grammar.parseFnTypeParams_sound`,
  `Silmaril.Languages.Rust.Grammar.parseFnTypeParams_complete`
- `Silmaril.Languages.Rust.Grammar.Visibility.Thms`:
  `Silmaril.Languages.Rust.Grammar.parseVisibilityPrefix_sound`,
  `Silmaril.Languages.Rust.Grammar.parseVisibilityPrefix_complete`

---

## Verified empirical probes (Rust 1.85.0 / Edition 2024 vs `syn` 2.0.98)

Two subtle boundary behaviors were probed directly against `rustc 1.85.0`
(`4d91de4e48198da2e33413efdcd9cd2cc0c46688`, `edition = "2024"`), a real
`proc-macro = true` crate, `proc-macro2 1.0.107`, and `syn 2.0.98`:

1. **`&` is `Spacing::Alone` in `&'a` under `rustc 1.85.0` `proc_macro` (and
   differs from `proc-macro2` string lexing).**
   - In a real `#[proc_macro]` invoked under `rustc 1.85.0 --edition=2024`:
     - `&'a T` yields `Punct('&', Alone), Punct('\'', Joint), Ident("a"), Ident("T")`.
     - `&&'a T` yields `Punct('&', Joint), Punct('&', Alone), Punct('\'', Joint), Ident("a"), Ident("T")`.
     - `'a: 'b` yields `Punct('\'', Joint), Ident("a"), Punct(':', Alone), Punct('\'', Joint), Ident("b")`.
   - Reason: `rustc` lexes `&` and the lifetime `'a` as distinct raw tokens
     before lowering lifetimes into `Punct('\'', Joint)` + `Ident("a")`, so `&`
     does not join with the synthesized apostrophe.
   - By contrast, `proc-macro2 1.0.107`'s fallback string parser
     (`"&'a T".parse::<proc_macro2::TokenStream>()`) emits
     `Punct('&', Joint), Punct('\'', Joint), Ident("a"), Ident("T")` (and
     `Punct('&', Joint), Punct('&', Joint), ...` for `&&'a T`).
   - `Silmaril/Languages/Rust/Token/Defs.lean` specifies the `rustc`
     `proc_macro` rule (`&` in `&'a` is `.alone`), implemented in
     `Silmaril/Languages/Rust/Token/Group.lean` and checked in both
     `Silmaril/Languages/Rust/Token/Checks.lean` (`&'a`, `&&'a`) and
     `Silmaril/Languages/Rust/Syntax/Checks.lean` (`referenceGroup`).

2. **Bare `gen` is reserved in Rust 2024 (`rustc 1.85.0`) but accepted as an
   identifier by `syn 2.0.98`.**
   - `rustc 1.85.0 --edition=2024` rejects `fn gen() {}` with
     `error: expected identifier, found reserved keyword 'gen'`, and accepts
     `fn r#gen() {}`. Under `--edition=2021`, `rustc 1.85.0` accepts
     `fn gen() {}`. This matches the pinned Rust Reference
     [`src/keywords.md`](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/keywords.md)
     (`KW_GEN : gen`, reserved in 2024+).
   - `syn 2.0.98` ([`src/ident.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/ident.rs),
     whose `accept_as_ident` match list notes Rust 1.65.0 keywords) omits
     `"gen"`. Probed directly with `syn = "=2.0.98"`:
     - `syn::parse_str::<syn::Ident>("gen")` returns `Ok("gen")`,
     - `syn::parse_str::<syn::ItemFn>("fn gen() {}")` returns `Ok(...)`,
     - `syn::parse_str::<syn::File>("fn f() { let gen = 1; }")` returns `Ok(...)`,
     - `syn::parse_str::<syn::Expr>("gen {}")` returns `Ok(...)`,
     - while `syn::parse_str::<syn::Ident>("async")` returns `Err("expected identifier, found keyword 'async'")`.
   - Consequence for Silmaril: edition-2024 keyword rules follow the pinned
     Rust Reference (`gen` reserved in 2024; `r#gen` allowed), not `syn 2.0.98`'s
     keyword table. `Grammar.isRust2024Reserved` defines the table in
     `Grammar/Rules.lean`, with fixtures in `Grammar/Checks.lean`.

---

## Four-layer architecture and coverage tables

### Layer 1: Raw lexer, trivia, and literals

Raw lexing partitions UTF-8 source bytes into contiguous `Lexeme` records whose
concatenated `text` reproduces the input verbatim (including whitespace and
comments). Reference:
[`src/lexical-structure.md`](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/lexical-structure.md).

| ID | Feature area | Pinned reference | Planned / landed Lean surface | Status | Explicit gaps and non-goals |
| --- | --- | --- | --- | --- | --- |
| `RS-LEX-01` | UTF-8 input, BOM, shebang, byte spans | [Input format](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/input-format.md) | `Source.Span`, `Token.RawStream`, `Token.lex`, `Token.Thms.lex_lossless` | **Checked (scoped)** | `lex` scans UTF-8 strings into `RawStream`, and `lex_lossless` proves raw spelling reconstruction + `eofByte = source.utf8ByteSize` (for `lex` only, not grouped `TokenStream` losslessness). UTF-8 BOM (`U+FEFF`) and `#!` shebangs (disambiguated from `#! /* trivia */ [attr]`) are explicitly rejected as `.unsupported` rather than stripped; CRLF is retained verbatim; span contiguity/monotonicity and UTF-8 boundary proofs are not yet proved. |
| `RS-LEX-02` | Whitespace and comments (line, nested block, doc comments) | [Whitespace](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/whitespace.md), [Comments](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/comments.md) | `Token.RawKind.{whitespace, lineComment, blockComment, docComment}`, `Token.lex`, `Token.group` | **Implemented (fragment)** | `lex` implements Rust `Pattern_White_Space`, `//` line comments, nested `/* /* */ */` depth tracking (with `.unterminatedComment`), and all four doc-comment forms (`///`/`//!`/`/**`/`/*!`, keeping `////`/`/**/`/`/***`/`/*** x */` ordinary and rejecting isolated CR in doc comments as `.invalidLexeme`). `group` projects all four doc forms into `# [ doc = "..." ]` / `# ! [ doc = "..." ]` with overlapping whole-comment spans, CRLF→LF normalization, and deterministic ordinary string escaping (checked in `Token.Checks`). No general comment/whitespace or doc-projection theorem yet. |
| `RS-LEX-03` | Identifiers and raw identifiers (`r#ident`) | [Identifiers](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/identifiers.md) | `Token.RawKind.word (raw : Bool)`, `Token.lex`, `Grammar.Parser.identifier`, `Syntax.Ident` | **Implemented (fragment)** | ASCII identifiers and `r#ident` raw identifiers are scanned and parsed, rejecting `r#`, `r#_`, `r#crate`, `r#self`, `r#Self`, `r#super`, and `r#0` (checked in `Token.Checks` and `Grammar.Checks`). Non-ASCII Unicode identifiers (UAX #31 `XID_Start`/`XID_Continue`, NFC checks) are rejected as `.unsupported`. |
| `RS-LEX-04` | Keywords (strict, reserved incl. 2024 `gen`, weak incl. `safe`/`raw`) | [Keywords](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/keywords.md) | `Token.RawKind.word` + `Grammar.isRust2024Reserved` | **Implemented (fragment)** | `Grammar.isRust2024Reserved` enforces the Rust 2024 strict + reserved keyword table (including `gen`, while allowing `r#gen`), checked in `Grammar.Checks`. Context-sensitive weak keywords (`macro_rules`, `union`, `safe`, `raw`; `'static` is handled in lifetime position) are not yet wired into grammar productions. |
| `RS-LEX-05` | Lifetimes and loop labels (incl. raw lifetimes `'r#ident`) | [Tokens §Lifetimes](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md) | `Token.RawKind.lifetime`, `Token.lex`, `Grammar.Parser.lifetime`, `Syntax.Lifetime` | **Implemented (fragment)** | `lex` scans ordinary ASCII lifetimes (`'a`, `'static`, `'_`), rejecting char literals `'x'` and raw/reserved lifetime forms `'r#lt`/`'a#` as `.unsupported`; `Grammar.Parser.lifetime` parses reference lifetimes (`'static` and non-reserved words). Raw lifetimes (`'r#...`), non-ASCII lifetimes, and loop labels are not yet admitted. |
| `RS-LEX-06` | Literals (int, float, char, string, raw string, byte, byte string, C-string `c"..."`/`cr#"..."#`, suffixes) | [Tokens §Literals](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md) | `Token.RawKind.{decimal, literal}`, `Token.LiteralKind.{string, rawString}`, `Token.lex` (fragment); planned remaining literal raw kinds | **Implemented (fragment)** | `lex` scans unsuffixed decimal integers with `_` separators (`12_3`, `01_2`, disambiguating `1..=2` and `0.field` from floats), unsuffixed ordinary `"..."` strings (direct Unicode, line breaks, quote/ASCII `\x00`–`\x7f` and Unicode scalar `\u{...}` escapes, backslash-newline continuations; retaining raw spelling and CRLF), and unsuffixed raw strings (`r"..."`, `r#"..."#`, ..., `0`–`255` opening hashes, closing at first `"` + matching `#`, extra `#` scanned as subsequent input, literal backslashes, Unicode/controls except isolated CR, retaining quotes, hash markers, and CRLF), checked in `Token.Checks`. Rejects isolated CR, invalid/unterminated escapes or strings, `>255` hashes, and `r##tag` as `.invalidLexeme`; rejects string suffixes and non-ASCII token starts as `.unsupported`. Raw lexical spelling preservation is proved by `Token.Thms.lex_lossless` (raw `lex` only, not grouped reconstruction or `rustc_lexer` equivalence). Hex/octal/binary ints, floats, numeric/string suffixes, char/byte/byte-string/raw-byte-string/C-string/raw-C-string literals remain `.unsupported`, and no string/raw-string/other literal AST node beyond `Expr.natLit` is landed. |
| `RS-LEX-07` | Punctuation, delimiters, reserved prefixes (`#`), Rust 2024 reserved guards (`##`) | [Tokens §Punctuation–Reserved guards](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/tokens.md) | `Token.RawKind.{punct, openDelim, closeDelim}`, `Token.lex` | **Implemented (fragment)** | Single-char punct (`+-*/%^!&\|=<>@.,;:#$?~`) and `()/{}/[]` delimiters are scanned; reserved identifier/lifetime prefixes (`word#`, `word"`, `word'`, `'a#`) and Rust 2024 reserved guards (`##`, `#"..."`) are rejected as `.unsupported` (checked in `Token.Checks`). Full multi-char operator tables beyond `->`, `::`, `==`, `=>` in `Grammar.Parser` are planned. |

### Layer 2: Balanced token trees (`proc_macro` model)

Balanced token trees sit between raw lexing and parsing: ordinary trivia is
dropped, physical delimiters `()`, `{}`, `[]` must balance, and multi-character
operators are represented as sequences of single-character `Punct` leaves with
`Spacing` (`joint` vs `alone`). Reference:
[`library/proc_macro/src/lib.rs`](https://github.com/rust-lang/rust/blob/1.85.0/library/proc_macro/src/lib.rs)
and
[`src/procedural-macros.md`](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/procedural-macros.md).

| ID | Feature area | Pinned reference | Planned / landed Lean surface | Status | Explicit gaps and non-goals |
| --- | --- | --- | --- | --- | --- |
| `RS-TT-01` | Balanced `Group` (`Parenthesis`, `Brace`, `Bracket`) and delimiter diagnostics | `proc_macro::Group`, `proc_macro::Delimiter` | `Token.Delimiter`, `Token.TokenTree.group`, `Token.group`, `Source.ErrorCode.{unexpectedClose, mismatchedClose, unclosedGroup}` | **Implemented (fragment)** | `Token.group` balances `()`/`{}`/`[]`, tracks `openSpan`/`closeSpan`/`eofByte`, and emits `unexpectedClose`, `mismatchedClose`, and `unclosedGroup` (with opener `relatedSpan`), checked in `Token.Checks`. No kernel-checked delimiter-balance or span-nesting theorem yet. `Delimiter::None` (invisible macro-expansion groups) is not in `Token.Delimiter` (see `RS-TT-05`). |
| `RS-TT-02` | `Punct` `Joint`/`Alone` spacing and lifetime projection (`&'a`) | `proc_macro::Punct`, `proc_macro::Spacing` | `Token.Spacing`, `Token.Leaf.punct`, `Token.group` | **Implemented (fragment)** | `Token.group` computes `Punct` spacing from raw byte adjacency *before* lifetime projection (`&'a` → `('&', .alone), ('\'', .joint), word "a"`; `&&'a` → `('&', .joint), ('&', .alone), ('\'', .joint), word "a"`), checked in `Token.Checks`. No kernel-checked spacing/projection theorem yet. |
| `RS-TT-03` | `Ident` (plain & `r#` raw) and `Literal` token leaves | `proc_macro::Ident`, `proc_macro::Literal` | `Token.Leaf.{word, decimal, literal}`, `Token.LiteralKind.{string, rawString}`, `Token.group` | **Implemented (fragment)** | `Token.group` projects `word` (retaining `r#`), `decimal`, `literal .string` (both from ordinary `"..."` source strings and generated doc-comment strings), and `literal .rawString` leaves (verbatim spelling including quotes and hash markers), checked in `Token.Checks`; remaining literal leaf kinds (byte/byte-string/raw-byte-string, C-string/raw-C-string, chars, floats, non-decimal/suffixed numbers) are planned. |
| `RS-TT-04` | Spans (byte intervals) vs `proc_macro::Span` hygiene | `proc_macro::Span` (stable 1.85.0: `call_site`, `mixed_site`, `resolved_at`, `located_at`, `source_text`) | `Source.Span` (half-open UTF-8 byte range), propagated by `Token.{lex,group}` and `Grammar.{Parser,Attribute}` | **Implemented (fragment)** | `Source.Span` models source byte ranges only (no span-monotonicity/containment theorem yet); tokens synthesized from doc comments carry overlapping whole-comment spans (including both bracket delimiter endpoints) to locate their source origin. **True non-support in pure syntax:** `rustc` compiler-internal hygiene (`SyntaxContext`, `call_site`/`mixed_site`/`resolved_at`/`located_at`), unstable 1.85.0 `Span` APIs (`def_site`, `source_file`, `byte_range`, `line`, `column`, `start`, `end`, `join`, `eq`, `parent`, `source`, `SourceFile`), `Diagnostic` emission API, `TokenStream::expand_expr`, and `quote!`. |
| `RS-TT-05` | True non-support at token-tree boundary | `proc_macro` / Reference [Macros](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/macros.md) | — | **Non-goal** | Unbalanced token streams cannot form a `TokenStream`. Ordinary comments/whitespace are not preserved in `TokenStream` (grouping is not lossless, while `lex_lossless` remains raw-only; doc comments are projected into `#[doc = "..."]` / `#![doc = "..."]` token trees with overlapping whole-comment spans). `Delimiter::None` invisible groups, `macro_rules!` expansion, proc-macro execution, and `#[cfg]` stripping are outside pure source tokenization. |

### Layer 3: Surface grammar (Rust Reference)

Grammar rows track recognition of Rust 2024 surface productions from balanced
token trees (or raw streams). Reference:
[`src/crates-and-source-files.md`](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/crates-and-source-files.md)
through
[`src/paths.md`](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/paths.md).

| ID | Feature area | Pinned reference | Planned / landed Lean surface | Status | Explicit gaps and non-goals |
| --- | --- | --- | --- | --- | --- |
| `RS-GRM-01` | Crate / source file, outer & inner attributes, visibility | [Crates](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/crates-and-source-files.md), [Attributes](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/attributes.md), [Visibility](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/visibility-and-privacy.md) | `Grammar.{parseFile, parseFileTrees, parseAttributePrefix, parseAttributedFile, parseAttributedFileTrees, parseItemDecorationPrefix, parseItemFile, parseItemFileTrees}`, `Grammar.Visibility.{Defs,Thms}`, `Grammar.ItemSequence`, `Frontend.{parseFile, parseAttributedFile, parseItemFile}`, `Syntax.{File,Items}`, `Attribute.Defs`, `Grammar.AttributedFile` | **Checked (scoped)** | **Restricted theorem scope:** `Grammar.Visibility.Thms.{parseVisibilityPrefix_sound, parseVisibilityPrefix_complete}` proves inductive soundness and completeness over grouped tokens for the optional visibility prefix (`pub`, `pub(crate)`, `pub(self)`, `pub(super)`) with exact written spans and unconsumed suffix (no fuel bound or name-resolution assumptions; covers this visibility production only). `pub(in path)` and malformed restrictions report `.parse`/`.expected`. Legacy `parseFile` and `parseAttributedFile` remain unchanged. `Frontend.parseItemFile` shares file-leading inner (`#![...]`) and per-item/per-field outer (`#[...]`) attribute placement via `Grammar.ItemSequence`, with optional Rust 2024 `unsafe(...)`, shared `SimplePath`, opaque payloads, and doc-comment integration (`Frontend.AttributeChecks` via `#5853` and `Frontend.ItemChecks` via `#5907`). Non-leading inner attributes report `.unsupported`; attributes inside parameters/signatures/blocks/expressions, `$crate`, `#[cfg]`/attribute evaluation, and visibility-scope resolution remain outside. |
| `RS-GRM-02` | Function items, parameters, return types, qualifiers | [Items](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items.md) | `Grammar.Parser.parseFunction`, `Syntax.FnItem`, `Syntax.Param` | **Implemented (fragment)** | Parses free `fn` with unique ordered type params, unique named binder params, optional joint `-> Ty`, and brace block body (duplicate names rejected after stripping `r#`), checked in `Grammar.Checks`. `const`/`async`/`unsafe`/`extern "ABI"` qualifiers, `self` receivers, pattern params, variadics, and `where` clauses are planned. |
| `RS-GRM-03` | Other items (`mod`, `use`, `extern crate`, `struct`, `enum`, `union`, `type`, `const`, `static`, `trait`, `impl`, `unsafe extern` blocks) | [Items](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items.md), [Structs](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/structs.md), [Use declarations](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/use-declarations.md), [External blocks](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/external-blocks.md) | `Syntax.Items`, `Grammar.Items`, `Frontend.Items`, `Frontend.ItemChecks` (see [rust-general-items.md](rust-general-items.md)) | **Implemented (fragment)** | Parses file-scope decorated free `fn`, named `struct` (braces, ordered decorated fields with `Grammar.parseTyPrefix` types and optional trailing comma, including empty `{}`), unit `struct S;`, and simple `use` (`SimplePath` + optional `as ident` or `as _` + `;`), checked in `Frontend.ItemChecks`. Live syntax only: no name/type/import/visibility resolution, no import normalization, no duplicate-name checks on new items/fields, and no `#[cfg]` evaluation. Tuple structs, struct generics/`where` clauses, nested/braced/glob `use`, `enum`, `mod`, `impl`, `trait`, `type`, `const`, `static`, `union`, `extern crate`, Rust 2024 `unsafe extern` blocks and `safe`/`unsafe` extern items, and macro items remain outside. |
| `RS-GRM-04` | Generics, bounds, HRTB `for<...>`, `where` clauses, Rust 2024 `use<..>` | [Generics](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/generics.md) | [`Grammar.FnTypeParams`](../../Silmaril/Languages/Rust/Grammar/FnTypeParams.lean), `Grammar.parseFnTypeParams`, `FnItem.typeParams : List Ident` | **Checked (scoped)** | Soundness holds at any fuel for the optional function clause, including `<>` and `<T, U,>`. The derivation records the exact remainder, the identifier order and spans, and distinct names after removing `r#`. Completeness holds when the fuel exceeds the number of parameters. The theorem assumes the grouped-token contract for lexical spellings and spans. Path type arguments remain implemented and fixture-checked. Bounds, defaults, lifetime/const parameters and arguments, `where`, `for<'a>`, and `use<..>` remain planned. |
| `RS-GRM-05` | Statements (`let`, `let ... else`, item stmts, expr stmts with/without `;`, macro stmts) | [Statements](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/statements.md) | `Grammar.Parser.parseBlockContents`, `Syntax.Stmt.{letBind, exprSemi, empty}`, `Syntax.Block` | **Implemented (fragment)** | Parses `let [mut] x [: T] = e;`, `e;`, `;`, and optional block tail (distinguishing absent tail vs explicit `()`), checked in `Grammar.Checks`. Semicolon-free block-expr statements before another statement or tail, uninitialized `let`, pattern `let`, `let ... else`, item statements, and macro statements are planned. |
| `RS-GRM-06` | Expressions (precedence, operators, control flow, closures, loops, match, ranges, raw borrows, async/const/try blocks) | [Expressions](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/expressions.md) | `Grammar.{parseExpr, parseExprTrees}`, `Grammar.Thms.{parseExpr_rightAssociated, parseExprTrees_rightAssociated}`, `Syntax.Expr` | **Checked (scoped)** | Parses single-segment (`Expr.path`) and multi-segment (`Expr.multiPath`) identifier paths (with optional `::<Ty, ...>`), unit, decimal literals, parens, `&`/`&mut`, `*`, right-associative `=` (rejecting joint `==`/`=>`), blocks, and postfix calls and [method calls](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/expressions/method-call-expr.md). `Frontend.Checks` checks call chains, block receivers, byte spans and malformed method suffixes from source; `Frontend.PathChecks` checks multi-segment expression paths and single-ident compatibility. `Grammar.Thms` proves `RightAssociated expr` for `parseExpr`/`parseExprTrees`. String/other literal ASTs, root/keyword/qualified paths, field access, the full operator precedence table, binary/unary ops, `&raw const`/`&raw mut`, `if`/`match`/`loop`/`while`/`for`, closures, structs/arrays/tuples/indexing, `.await`, `?`, `return`/`break`/`continue`, ranges, casts, `async`/`const` blocks, assignment-place validation, method/path resolution, and full parser soundness/completeness theorems are not landed. |
| `RS-GRM-07` | Patterns (bindings, wildcards, literals, ranges, tuples, slices, structs, paths, or-patterns, `@` subpatterns, `&`/`ref`) | [Patterns](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/patterns.md) | `Grammar.Parser.binder`, `Syntax.Binder` (fragment) | **Implemented (fragment)** | Parses `[mut] ident` binders in `fn` parameters and `let` statements, checked in `Grammar.Checks`; full pattern grammar is planned. |
| `RS-GRM-08` | Types (paths, references, raw pointers, arrays, slices, tuples, fn pointers, `dyn Trait`, `impl Trait`, `!`, `_`) | [Types](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/types.md) | `Grammar.Parser.parseTy`, `Syntax.Ty.{path, multiPath, unit, ref}` | **Implemented (fragment)** | Parses single-segment (`Ty.path`) and multi-segment (`Ty.multiPath`) identifier type paths with optional direct `<...>` or turbofish `::<...>` type args per segment, `()`, and `&['a\|'static\|'_] [mut] T`, checked in `Grammar.Checks` and `Frontend.PathChecks`. Root/keyword/qualified type paths, parenthesized type-path args, raw pointers, slices, arrays, tuples, `fn(...)`, `dyn`, `impl`, `!`, `_`, and lifetime/const args in type paths are excluded or planned. |
| `RS-GRM-09` | Paths, turbofish `::<...>`, qualified paths `<T as Trait>::Item`, macro invocations | [Paths](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/paths.md), [Macros](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/macros.md) | `Grammar.Parser` (joint `::`, per-segment type args), `Grammar.SimplePath` (`SimplePath`, `parseSimplePathPrefix`), `Frontend.Macro` (`MacroPayload`, `MacroInvocation`, `parseMacroInvocationPrefix`, `parseMacroInvocation`), `Syntax.{PathArguments, PathSegment, PathStep, MultiSegmentPath}`, `Expr.{path, multiPath}`, `Ty.{path, multiPath}` | **Implemented (fragment)** | Parses single-identifier (`Ty.path`/`Expr.path`, preserving original AST compatibility) and multi-segment (`Ty.multiPath`/`Expr.multiPath`) identifier paths with joint `::` separators and per-segment type args (direct `<...>` or turbofish `::<...>` in types; turbofish `::<...>` in expressions), checked in `Frontend.PathChecks`. Shared `Grammar.SimplePath` parses optional leading `::` and `crate`/`self`/`super`/identifier segments (excluding `Self`, `$crate`, and generic args) for attributes, standalone macro invocations, and simple `use` declarations. `Frontend.Macro` parses standalone unexpanded `SimplePath ! ( \| [ \| { ... } )` invocations with verbatim grouped payloads (checked in `Frontend.MacroChecks`): `parseMacroInvocationPrefix` preserves residual sibling trees including any `;` terminator, whereas bare raw-source `parseMacroInvocation` requires EOF and rejects trailing `;` as `.trailingInput`. General `Expr`/`Ty` paths still exclude (`.unsupported`) leading `::`, keyword segments (`crate`/`self`/`super`/`Self`), qualified paths (`<T as Trait>::Item`), parenthesized type-path args, and recognizable lifetime/const args; `Item`/`Stmt`/`Expr` macro placement (`MacroInvocationSemi`) and `macro_rules!` definitions remain outside; macro expansion and hygiene are **Non-goals**. |

### Layer 4: `syn`-style AST (`syn 2.0.98` orientation)

The AST layer organizes parsed syntax into clean, algebraic Lean types inspired
by [`dtolnay/syn` 2.0.98](https://github.com/dtolnay/syn/tree/2.0.98), without
claiming Rust trait/API parity (`Parse`, `ToTokens`, `Spanned`, `Visit`,
`VisitMut`, `Fold`, `Token![]`, or `proc_macro2` runtime interop).

| ID | Feature area | `syn 2.0.98` reference | Planned / landed Lean surface | Status | Explicit gaps and non-goals |
| --- | --- | --- | --- | --- | --- |
| `RS-AST-01` | File & Item hierarchy (`File`, `Item`, `ItemFn`, `ItemStruct`, `ItemEnum`, `ItemTrait`, `ItemImpl`, ...) | [`src/file.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/file.rs), [`src/item.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/item.rs) | `Syntax.{File, FnItem}`, `Grammar.{AttributedFile, AttributedFnItem}`, `Syntax.Items` (`ItemFile`, `Decorated`, `ItemDecoration`, `Item.{fnItem, structItem, useItem}`, `StructItem`, `StructBody.{named, unit}`, `StructField`, `UseItem`, `UseAlias`, `UseAliasTarget`) | **Carrier fragment** | Legacy `File`, `FnItem`, `AttributedFile`, and `AttributedFnItem` remain unchanged. `Syntax.Items` adds the reusable `ItemFile`/`Item` facade for decorated free `fn`, named/unit `struct`, and simple `use` (with optional `as` alias). `enum`, `mod`, `impl`, `trait`, `type`, `const`, `static`, `union`, `extern crate`, `unsafe extern`, macro items, tuple/generic structs, and nested/glob `use` remain planned. |
| `RS-AST-02` | Expression AST (`Expr` variants, explicit parens, blocks, calls) | [`src/expr.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/expr.rs) | `Syntax.Expr`, `Syntax.Block` | **Carrier fragment** | `Grammar.parseExpr` preserves explicit `paren` and distinguishes an absent block tail from a unit tail. `Expr.methodCall` retains the receiver, dot, method identifier, optional `::<...>` span and types, and argument group span and expressions. `Expr.multiPath` records multi-segment identifier paths while `Expr.path` preserves single-identifier compatibility. String/raw-string/other literal AST variants beyond `Expr.natLit`, field access, binary operators, control flow, and expression-position macros remain planned. |
| `RS-AST-03` | Statement & Pattern AST (`Stmt`, `Local`, `Pat`) | [`src/stmt.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/stmt.rs), [`src/pat.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/pat.rs) | `Syntax.Stmt`, `Syntax.Binder` | **Carrier fragment** | Covers `letBind`, `exprSemi`, `empty`, and `Binder` (now populated by `Grammar.Parser`); full `Pat`, `LocalInit` (`else` diverge), and item/macro statements are planned. |
| `RS-AST-04` | Type & Path AST (`Type`, `Path`, `PathSegment`, `GenericArgument`, `QSelf`) | [`src/ty.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/ty.rs) | `Syntax.{Ty, Ident, Lifetime, PathArguments, PathSegment, PathStep, MultiSegmentPath}`, `Grammar.SimplePath` (`SimplePath`, `SimplePathSegment`, `SimplePathStep`) | **Carrier fragment** | Covers `Ty.{path, multiPath, unit, ref}`, `Expr.{path, multiPath}`, `Ident`, `Lifetime`, multi-segment identifier paths (retaining `Ty.path`/`Expr.path` for single-identifier paths), and shared `SimplePath` (used by attributes via `AttributePath`, standalone macro invocations, and simple `use`); full `Type` and general `Expr`/`Ty` root/keyword/qualified `Path`/`QSelf` are planned. |
| `RS-AST-05` | Generics, attributes, visibility, and unexpanded macro nodes | [`src/generics.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/generics.rs), [`src/attr.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/attr.rs) | `Attribute.{Attribute, AttributeStyle, AttributePath, AttributePathSegment, AttributeInput, AttributeUnsafe}`, `Grammar.{AttributedFile, AttributedFnItem}`, `Syntax.Items` (`Visibility`, `VisibilityScope`, `ItemDecoration`, `Decorated`), `Frontend.Macro` (`MacroPayload`, `MacroInvocation`), `FnItem.typeParams` (fragment) | **Carrier fragment** | Source attributes with opaque grouped-token payloads, optional visibility (`pub`, `pub(crate)`, `pub(self)`, `pub(super)`), and standalone unexpanded `MacroInvocation` (holding balanced `List TokenTree` payload) are landed; `Generics`, `WhereClause`, `pub(in path)`, `Item`/`Stmt`/`Expr` macro placement, and `macro_rules!` definitions remain planned. |
| `RS-AST-06` | `Verbatim` fallback vs diagnostic carrier contract | [`src/lib.rs`](https://github.com/dtolnay/syn/blob/2.0.98/src/lib.rs) (`Expr::Verbatim`, `Item::Verbatim`, `Type::Verbatim`, `Pat::Verbatim`) | `Source.ErrorCode.unsupported`, emitted by `Token.lex` and `Grammar.{Parser,AttributedFile,ItemSequence,Items}` (no `Verbatim` variant in `rust2024V1`) | **Implemented (fragment)** | `syn 2.0.98` uses `Verbatim(TokenStream)` variants for some uninterpreted syntax. `rust2024V1` actively reports out-of-profile syntax (non-decimal/float/char/byte/C/suffixed literals, BOM/shebang, reserved guards/prefixes, root/keyword/qualified/parenthesized general paths, lifetime/const path args, non-leading inner attributes, parser recursion budget exhaustion) via `ErrorCode.unsupported` rather than a `Verbatim` AST node. |
| `RS-AST-07` | `syn` Rust crate API & trait ecosystem | `syn::{parse, visit, fold, spanned, Token!}` | — | **Non-goal** | Lean does not replicate `syn`'s Rust traits, `proc_macro2` runtime bridge, or Rust 1.65 keyword table (e.g., `syn 2.0.98` accepting bare `gen`). |

### Fixtures, checks, and proof obligations

| ID | Feature area | Planned / landed Lean surface | Status | Explicit gaps and non-goals |
| --- | --- | --- | --- | --- |
| `RS-FIX-01` | Hand-built AST & token-tree fixtures and `rfl` checks | `Silmaril.Languages.Rust.Syntax.{Fixtures,Checks}` | **Carrier fragment** | 10 hand-built AST fixtures + 1 `(&'a T)` token-tree fixture checked by `rfl` on `main` (reproduced from explicit token trees in `Grammar.Checks` and from raw source strings via `cbv` in `Frontend.Checks`). |
| `RS-FIX-02` | Executable lexer/grouper/parser/frontend regressions and scoped `Thms.lean` laws | `Silmaril.Languages.Rust.Token.{Checks,PrivacyChecks,Thms}`, `Silmaril.Languages.Rust.Grammar.{Checks,Thms}`, `Silmaril.Languages.Rust.Grammar.Visibility.Thms`, `Silmaril.Languages.Rust.Frontend.{Defs,Checks,PathChecks,AttributeChecks,Macro,MacroChecks,Items,ItemChecks}`, `Silmaril.Proofs.Languages.Rust.{Token.Lex,Grammar.Assignment,Grammar.FnTypeParams,Grammar.Visibility}` | **Checked (scoped)** | **Kernel-checked theorems on `main`:** raw `lex_lossless` (raw `lex` spelling reconstruction incl. ordinary and raw strings—not grouped reconstruction or `rustc_lexer` equivalence), `parseExpr_rightAssociated` / `parseExprTrees_rightAssociated`, function type-parameter correspondence (`RS-GRM-04`), and optional visibility prefix correspondence (`Grammar.Visibility.Thms.parseVisibilityPrefix_{sound,complete}`, `RS-GRM-01`). **Fixture/`cbv`/`#guard` checks on `main`:** `Token.{Checks,PrivacyChecks}` (incl. ordinary/raw strings and doc projection), `Grammar.Checks` (explicit-tree `rfl`), `Frontend.{Checks,PathChecks,AttributeChecks}` (fixtures, method calls, multi-segment paths, file/free-`fn` attributes, and end-to-end doc-comment integration across all four forms/attachment, UTF-8 ranges, explicit doc string spelling/span, and misplaced inner diagnostic via `#5853`), `Frontend.MacroChecks` (standalone unexpanded macro invocations, verbatim grouped payloads, residual sibling preservation, EOF/`.trailingInput` diagnostics via `#5901`), and `Frontend.ItemChecks` (decorated mixed files, named/unit structs, simple `use` with alias, `pub`/`pub(crate\|self\|super)`, residual siblings, negative diagnostics, and `parseVisibilityPrefix_complete` instantiation via `#5907`). Not yet landed on `main`: `Frontend/Thms.lean`, span-contiguity/monotonicity theorems, `group` balance/spacing/doc-projection theorems, full parser soundness/completeness/round-trip proofs, and automated differential corpus harness against `rustc 1.85.0`. |

---

## Coverage blockers and next increments

Moving past `rust2024V1` separates two distinct capability boundaries—pure
`proc_macro`-shaped token interchange and `syn`-scale AST coverage—while
preserving full `rustc`/`proc_macro`/`syn` runtime and trait-API equivalence as
explicit **Non-goals** (`RS-TT-04`, `RS-TT-05`, `RS-AST-07`).

### Hard `proc_macro`-shaped interchange blockers (ranked)

1. **Remaining literal families (`RS-LEX-06`, `RS-TT-03`):** Unsuffixed ordinary
   `"..."` strings, unsuffixed raw strings (`r"..."`, `r#"..."#`, ..., up to
   255 hashes), and all four doc-comment forms (`///`, `//!`, `/**`, `/*!`) are
   now landed in `Token.{Lex,Group}`. Remaining literal families—byte literals
   (`b'...'`), byte strings (`b"..."`, `br#"..."#`), C-strings (`c"..."`,
   `cr#"..."#`), char literals (`'x'`), hex/octal/binary integers, floats, and
   numeric/string suffixes—still report `.unsupported` and block general
   token-tree interchange over arbitrary Rust source files.
2. **Unicode identifiers, raw lifetimes, BOM, and shebangs (`RS-LEX-01`, `RS-LEX-03`, `RS-LEX-05`, `RS-LEX-07`):**
   Adding UAX #31 `XID_Start`/`XID_Continue` identifiers, raw lifetimes
   (`'r#ident`), and BOM/shebang stripping broadens lexing beyond ASCII
   source files.
3. **Macro placement and definitions (`RS-GRM-09`, `RS-AST-05`):**
   Standalone unexpanded `MacroInvocation` (`path!(...)` holding exact grouped
   token payloads) is now landed in `Frontend.Macro`, closing the standalone
   token-tree interchange seam. Integrating unexpanded invocations into item,
   statement, and expression positions (`MacroInvocationSemi` / `Item` / `Stmt`
   / `Expr`) and parsing `macro_rules!` definitions remain outside the grammar.
4. **Invisible / synthetic groups (`RS-TT-01`, `RS-TT-05`):** Pure source
   grouping only forms physical `()`/`{}`/`[]` groups; `Delimiter::None` is an
   explicitly separate synthetic-stream boundary (**Non-goal** in pure source
   tokenization) needed only if a downstream macro-expansion consumer ever feeds
   interpolated token streams.
5. **Compiler hygiene as a separate boundary (`RS-TT-04`, `RS-TT-05`):**
   `proc_macro::Span` carries compiler-private `SyntaxContext`
   (`call_site`/`mixed_site`/`resolved_at`/`located_at`), which is a semantic
   hygiene boundary rather than missing byte-offset metadata. Keeping
   `Source.Span` pure source byte ranges intentionally excludes hygiene and
   `proc_macro` crate API parity (**Non-goal**).

### Hard `syn`-scope blockers (ranked)

1. **Remaining `Item` families, struct/use forms, `pub(in path)`, and macro/attribute placement (`RS-GRM-01`, `RS-GRM-03`, `RS-GRM-09`, `RS-AST-01`, `RS-AST-05`):**
   Decorated free `fn`, named/unit `struct`, simple `use` (with optional `as`
   alias), and `pub`/`pub(crate|self|super)` visibility are now landed in the
   reusable `ItemFile` facade (`#5907`). The primary AST blockers are remaining
   item families (`enum`, `mod`, `impl`, `trait`, `type`, `const`, `static`,
   `union`, `extern crate`, Rust 2024 `unsafe extern` blocks), tuple structs,
   generic structs and `where` clauses, `pub(in path)` visibility restrictions,
   nested/braced/glob `use` trees, `Item`/`Stmt`/`Expr` macro placement and
   `macro_rules!` definitions, and attribute attachment on parameters,
   statements, and expressions.
2. **Richer `Expr`, `Type`, `Pat`, `Path`, literal ASTs, and `GenericArgument` ASTs (`RS-GRM-04`, `RS-GRM-06`, `RS-GRM-07`, `RS-GRM-08`, `RS-GRM-09`, `RS-AST-02`, `RS-AST-03`, `RS-AST-04`):**
   String/raw-string/other literal AST nodes (beyond `Expr.natLit`),
   root/keyword/qualified paths (`::...`, `crate`/`self`/`super`/`Self`,
   `<T as Trait>::Item`) in general `Expr`/`Ty` positions (noting shared
   `SimplePath` already admits leading `::` and `crate`/`self`/`super` for
   attributes, standalone macros, and simple `use`), lifetime and const generic
   parameters/arguments, bounds/`where` clauses, compound types
   (`*const`/`*mut`, slices, arrays, tuples, `fn(...)`, `dyn`, `impl`), general
   patterns, field access, binary operators, and control flow remain outside
   the current AST.
3. **`Verbatim`, printing, traversal, and broader proof coverage (`RS-AST-06`, `RS-AST-07`, `RS-FIX-02`):**
   An explicit policy for `ErrorCode.unsupported` vs `Verbatim` fallback,
   Lean-native pretty-printing/traversal helpers, and extending proof coverage
   beyond `lex_lossless`, `parseExpr_rightAssociated`,
   `parseFnTypeParams_{sound,complete}`, and
   `parseVisibilityPrefix_{sound,complete}` enable source-level rewrites and
   stronger grammar guarantees—without targeting `syn`'s Rust traits (`Parse`,
   `ToTokens`, `Spanned`, `Visit`, `VisitMut`, `Fold`, `Token![]`) or
   `proc_macro2` runtime parity (**Non-goal**).

### Near-term prioritization

1. **Lowering method calls for the parent `Cell` surface (`RS-GRM-06`,
   `RS-AST-02`):** The parser records `cell.get()` and `cell.set(v)` as method
   calls. Method resolution and lowering to `Cell` actions remain downstream
   work (`BorrowLowering` and `CellLowering` semantics are unchanged by the
   syntax increments).
2. **Completed milestones on `main`:** Declarative grammar correspondence for
   function type-parameter clauses (`#5795`, `RS-GRM-04`), file-leading inner
   and per-free-`fn` outer attributes (`#5816`, `RS-GRM-01`, `RS-AST-05`),
   ordinary strings and doc-comment normalization (`#5827`, `RS-LEX-02`,
   `RS-LEX-06`, `RS-TT-03`), multi-segment identifier paths (`#5818`,
   `RS-GRM-09`, `RS-AST-04`), end-to-end doc-attribute integration checks in
   `Frontend.AttributeChecks` (`#5853`, `RS-FIX-02`), unsuffixed raw-string
   tokens (`#5898`, `RS-LEX-06`, `RS-TT-03`), shared `SimplePath` and
   standalone unexpanded macro invocations (`#5901`, `RS-GRM-09`, `RS-AST-05`),
   and decorated named/unit structs, simple `use` with alias, reusable `Item`
   facade, and inductive visibility soundness/completeness (`#5907`, `RS-GRM-01`,
   `RS-GRM-03`, `RS-AST-01`, `RS-AST-05`, `RS-FIX-02`).
3. **Remaining `Item`/struct/`use`/visibility forms, macro placement, literal/path
   ASTs, and lexer coverage (*planned next*):** Expand `ItemFile` to `enum`,
   `mod`, `impl`, tuple/generic structs, `pub(in path)`, nested/glob `use`, and
   macro placement/`macro_rules!`; add string/other literal ASTs and general
   `Expr`/`Ty` root/keyword/qualified paths; and close remaining literal token
   families and Unicode/raw-lifetime lexing gaps.

---

## Reproducible verification commands

All commands below were verified directly against `rustc 1.85.0`
(`4d91de4e48198da2e33413efdcd9cd2cc0c46688`, `edition = "2024"`) and
`syn = "=2.0.98"`:

1. **Verify Rust 2024 reserves bare `gen` while allowing `r#gen` (and 2021 allows `gen`):**

   ```sh
   # Fails on Rust 1.85.0 with: error: expected identifier, found reserved keyword `gen`
   echo 'fn gen() {}' | rustup run 1.85.0 rustc --edition=2024 --crate-type=lib - -o /tmp/gen2024.rlib

   # Succeeds on Rust 1.85.0 (dead_code warning only)
   echo 'fn r#gen() {}' | rustup run 1.85.0 rustc --edition=2024 --crate-type=lib - -o /tmp/rgen2024.rlib
   echo 'fn gen() {}'   | rustup run 1.85.0 rustc --edition=2021 --crate-type=lib - -o /tmp/gen2021.rlib
   ```

2. **Verify `proc_macro` `&'a` spacing (`Alone`) and `syn 2.0.98` accepting bare `gen`:**
   In a temporary Cargo workspace run with `rustup run 1.85.0 cargo run`
   (`edition = "2024"`) with a `proc-macro = true` helper dumping
   `TokenTree::Punct(p) => (p.as_char(), p.spacing())` and
   `syn = { version = "=2.0.98", features = ["full"] }`:
   - `inspect_tt!(&'a T)` prints `Punct('&', Alone), Punct('\'', Joint), Ident("a"), Ident("T")`.
   - `inspect_tt!(&&'a T)` prints `Punct('&', Joint), Punct('&', Alone), Punct('\'', Joint), Ident("a"), Ident("T")`.
   - `"&'a T".parse::<proc_macro2::TokenStream>()` (`proc-macro2 1.0.107`) prints `Punct('&', Joint), Punct('\'', Joint), Ident("a"), Ident("T")`.
   - `syn::parse_str::<syn::Ident>("gen")` returns `Ok("gen")`, and `syn::parse_str::<syn::ItemFn>("fn gen() {}")` returns `Ok(...)`.

3. **Verify the landed Lean scanner, grouper, grammar, frontend, theorem, and syntax check modules (in a Lean/Lake environment):**

   ```sh
   lake build --wfail \
     +Silmaril.Languages.Rust.Token.Thms \
     +Silmaril.Languages.Rust.Token.Checks \
     +Silmaril.Languages.Rust.Token.PrivacyChecks \
     +Silmaril.Languages.Rust.Grammar.Thms \
     +Silmaril.Languages.Rust.Grammar.Visibility.Thms \
     +Silmaril.Languages.Rust.Grammar.Checks \
     +Silmaril.Languages.Rust.Frontend.Checks \
     +Silmaril.Languages.Rust.Frontend.PathChecks \
     +Silmaril.Languages.Rust.Frontend.AttributeChecks \
     +Silmaril.Languages.Rust.Frontend.MacroChecks \
     +Silmaril.Languages.Rust.Frontend.ItemChecks \
     +Silmaril.Languages.Rust.Syntax.Checks
   ```

   *(On `main`, these modules were verified by exact-head `CI` runs
   [`46373270082`](https://github.com/hiloopai/silmaril-lean/actions/runs/46373270082)
   (`#5715`, head `344fb756704c6ce4049aae3e93cc3338cd14199b`, merged at
   `61c2a39d66629e5b032520f56af29e9b6bfd85a2`),
   [`46374727210`](https://github.com/hiloopai/silmaril-lean/actions/runs/46374727210)
   (`#5742`, head `f2fa659861f065620ffbe2438e504c378dd04d12`, merged at
   `0ba39c87ea1d70195c256a8b633789fb1a2b576b`),
   [`46374965803`](https://github.com/hiloopai/silmaril-lean/actions/runs/46374965803)
   (`#5747`, head `667ddff80ef86b72555b5d3ef315f0b3d219c6f5`, merged at
   `6a93129490da312ce44e046c017ec1728519edd3`),
   [`46375966675`](https://github.com/hiloopai/silmaril-lean/actions/runs/46375966675)
   (`#5764`, head `16d38e37714296e9c9dbb466c054ef1327420d54`, merged at
   `c99ed56dc245740a029d601bd251e4aa612a890e`),
   [`46377775283`](https://github.com/hiloopai/silmaril-lean/actions/runs/46377775283)
   (`#5787`, head `ed80c1d288e259d3ad8a6861821c768779869f65`, merged at
   `32e38024f0189ea5869d5c07480f2b575cb181da`),
   [`46378063314`](https://github.com/hiloopai/silmaril-lean/actions/runs/46378063314)
   (`#5795`, head `8e5dd5cc6efbf93a0d7bb2839ce78218f90ddb13`, merged at
   `64743b0d209709bfd1e4ec3747709305f0324f5a`),
   [`46379880529`](https://github.com/hiloopai/silmaril-lean/actions/runs/46379880529)
   (`#5816`, head `c2855ce4e3a75c5bc6884bfee3563281f03f1ce8`, merged at
   `5c696251b39de172ebe3b51af471bc61ef64a912`),
   [`46380333502`](https://github.com/hiloopai/silmaril-lean/actions/runs/46380333502)
   (`#5827`, head `f89596d4e4bd299deaddbb05ff89fc8f7965de0b`, merged at
   `bd095b10f9ea97d8bc332256f18ac6880f14813c`),
   [`46381086474`](https://github.com/hiloopai/silmaril-lean/actions/runs/46381086474)
   (`#5818`, head `7b6fcf298a28c5cd034469eade50e6d2e21ab550`, merged at
   `ad384d1368f6fee34c579ba072d98f52ec1e3607`),
   [`46382226036`](https://github.com/hiloopai/silmaril-lean/actions/runs/46382226036)
   (`#5853`, head `dc825023e0e9a0a769274206efec946fab71c259`, merged at
   `5f2719b41cebf03b118e7c9efd812394b5f2d377`),
   [`46385313468`](https://github.com/hiloopai/silmaril-lean/actions/runs/46385313468)
   (`#5898`, head `56061601da792b2eaed2aed616fce00a368a6251`, merged at
   `42947738bbaefcb0e6312540e3394b02189eefef`),
   [`46385440979`](https://github.com/hiloopai/silmaril-lean/actions/runs/46385440979)
   (`#5901`, head `4220a1c106d7fe1e85b8abccf230cc022c7c548b`, merged at
   `29a1a62ab7d70147dac8d1e247e093e8f7772c7d`), and
   [`46386572397`](https://github.com/hiloopai/silmaril-lean/actions/runs/46386572397)
   (`#5907`, head `3d69885d5571c30a520a2de37419f5592e274ad3`, merged at
   `9fa194367fc82d325de340b1b7595f9c007c7640`).)*
