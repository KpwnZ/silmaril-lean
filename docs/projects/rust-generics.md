# Rust 2024 generic declarations and bounds

Import `Silmaril.Languages.Rust.Grammar.Generics` for the standalone productions
over grouped source. The input uses the spelling, adjacency, and half-open
UTF-8 ranges of `TokenStream`. Supply the source EOF byte or the closing
delimiter's start byte when calling inside a group.

## Admitted syntax

- An optional `<...>` list with lifetime parameters, type parameters, and
  `const name: Ty` parameters in written order. An explicit `<>` and a trailing
  comma are admitted. Lifetime and type declarations may have a colon and
  bounds. A written colon with an empty list is distinct from no colon.
- Lifetime bounds admit lifetime tokens, including raw spellings, `'static`,
  and `'_`. Type bounds also admit unqualified type paths as trait bounds.
  A trait bound may have a leading `?`, with or without parentheses enclosing
  the entire trait bound. Both bound lists preserve `+` between bounds and a
  trailing `+` after a bound. Lifetime bounds have no `?` or parentheses.
- An optional `where` clause with zero or more `Ty: bounds` or
  `lifetime: lifetime-bounds` predicates, written commas, and an optional
  trailing comma after a predicate. The prefix ends before a brace group, a
  semicolon, or EOF. An alias header with a following `=` is deferred.
- The existing type and type-path productions determine the recursive type
  fragment, including qualified types such as `<T as Tr>::Assoc`, also inside
  a path's type arguments. A standalone qualified path in trait position is
  outside the trait-bound production. Immediately after `where`, `<Name>` is
  reserved by this rustc version for generics on the clause itself. The
  projection `<Name>::Assoc` may occur after a comma or in a parenthesized type.

The AST retains introducers, separators, delimiters, and written identifier
forms. Embedded types and trait paths retain the original token trees beside
the shared AST. For example, a shared single-segment `Ty.path` summarizes
`Box<>` as a path with zero arguments, while its `GenericSpelling.trees` retains
both angle tokens. Prefix results return suffix trees directly from the input,
including an adjacent `>` with its original spacing.

Parameter attributes, type and const defaults, higher-ranked bounds and
predicates, associated type bindings and equality predicates, precise captures
(`use<...>`), parenthesized trait path arguments, lifetime path arguments,
explicit const arguments, and other bound modifiers are deferred. Bare
identifiers in type-argument position retain the shared type-shaped AST.
Name resolution would be needed to decide whether one denotes a type or const.

These are syntax productions. They preserve duplicate names, lifetime
declaration order, lexical spellings in places subject to later validation,
and unresolved bounds such as `?Tr`. The Reference restricts declaration
order and allowable const parameter types, among other rules. Validation,
instantiation, and resolution are outside the API.

## Grouped-token API

```lean
import Silmaril.Languages.Rust.Grammar.Generics

open Silmaril.Languages.Rust

#check (Grammar.parseGenericParamsPrefix :
  Nat → List TokenTree → Except Diagnostic (Option GenericParams × List TokenTree))
#check (Grammar.parseWhereClausePrefix :
  Nat → List TokenTree → Except Diagnostic (Option WhereClause × List TokenTree))
#check (Grammar.parseLifetimeBoundsPrefix :
  Nat → (TokenTree → Bool) → List TokenTree →
    Except Diagnostic (BoundsClause Lifetime × List TokenTree))
#check (Grammar.parseTypeBoundsPrefix :
  Nat → (TokenTree → Bool) → List TokenTree →
    Except Diagnostic (BoundsClause GenericBound × List TokenTree))
```

Each parser returns `none` and the original list when its introducer is
absent, and propagates a diagnostic when a written clause is malformed.
The item production determines whether the final suffix is legal in that
position. The two bounds parsers begin at a required colon and accept EOF or
the caller's terminal sibling as the boundary. They leave that sibling
unconsumed.

## Named-field struct integration

`Frontend.parseItemFile` and `Grammar.parseItemPrefix` use the same struct
production at file scope and in inline modules. After the name it calls
`parseGenericParamsPrefix`, then calls `parseWhereClausePrefix` on that
suffix. If either clause was written, the next sibling must be the field
brace group. `Item.genericStructItem` stores the two optional ASTs, the struct
keyword and name, both brace spans and the decorated named fields. The item
decoration carries the outer attributes and visibility. `Item.span` runs
from the keyword through the closing brace. The prefix returns the original
siblings after that brace. An explicit `<>` and a `where` with no predicates
each count as a written clause. Rust 1.85.0 also parses a populated `where`
clause without angle parameters.

`Item.structItem` still represents the existing named and unit forms without
either clause. Tuple and generic unit structs, generic unions, and new
generic forms on functions and other items are outside this integration. The
existing free-function productions still accept their bare type parameter
lists. The legacy `Frontend.parseFile` remains a free-function parser, and
the Cell and Borrow lowering adapters still consume their existing function
AST fragment. Validation and name resolution remain separate from parsing.
[General file items](rust-general-items.md#accepted-syntax)

The following probes use the same pinned parser as the standalone tests
below. They cover a decorated struct with all three parameter kinds and
mixed bounds and predicates, where-only forms, nesting, malformed syntax,
and scope boundaries.
[Rust 1.85.0 item parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/item.rs)

```sh
set -eu
rustup toolchain install 1.85.0 --profile minimal
rustup run 1.85.0 rustc -vV |
  grep -qx 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'
probe() {
  printf '%s\n' "$1" | RUSTC_BOOTSTRAP=1 rustup run 1.85.0 rustc \
    --edition=2024 --crate-type=lib -Zunpretty=ast-tree -
}

# Both parsers admit these item files.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
#[a] pub(crate) struct r#gen<'a:'static,T:(?Tr)+'a,const N:Box<Vec<T>>,> where T:Tr+'a,'a:'static+, { #[f] pub β: Box<T>, }
struct Empty<> {} mod m { struct W where u8: Copy, {} struct Tail; } struct Last {}
struct W where {}
struct Q<T> where Box<<T as Tr>::Assoc>: Tr { f: Box<<T as Tr>::Assoc> }
mod m { #[a] pub struct S<'a, T, const N: usize> where T: 'a { f: &'a T } }
struct S<T> {} fn f<T>() {}
RS

# Rustc parses these forms, which the shared Lean item grammar defers.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
struct S<T>(T);
struct S<T>;
struct S where u8: Copy;
union U<T> { f: T }
fn f<T: Tr>() {}
fn f<T>() where T: Tr {}
impl<T> S<T> {}
trait Tr<T> {}
fn f() { struct S<T> { f: T } }
struct S<T = u8> {}
struct S<T> where for<'a> T: Tr {}
RS

# Both parsers reject these item files.
while IFS= read -r source; do
  if probe "$source" >/dev/null 2>&1; then
    printf 'unexpected rustc parser success: %s\n' "$source" >&2
    exit 1
  fi
done <<'RS'
struct S<T,,U> {}
struct S<T> where T: Tr U: Tr {}
struct S<T> where , {}
struct S<T> where T: Tr
mod m { struct S<T> where T: Tr }
struct S<T> {
struct S<T> { f: T g: T }
struct S<T>> {}
struct S<T> {};
RS
```

The integration regressions check exact header, field and decoration ASTs,
original siblings, and diagnostics at source EOF and the module's closing
brace. The test module is
`Silmaril.Languages.Rust.Frontend.GenericStructChecks`.

## Enum integration

`Frontend.parseItemFile` and `Grammar.parseItemPrefix` admit brace-bodied
enums at file scope and in inline modules. After the name, the enum production
calls `parseGenericParamsPrefix` and then `parseWhereClausePrefix`. A written
clause selects `Item.genericEnumItem`, including an explicit `<>` or a `where`
with zero predicates. `GenericEnumItem` stores both optional clause ASTs, the
keyword and name, both brace spans, and the ordered `Decorated EnumVariant`
list. `Item.span` runs from `enum` through the closing brace, excluding item
decoration. The prefix returns the original siblings after the brace.

With neither clause, the production returns `Item.enumItem` with the existing
`EnumItem` carrier. Both cases share the same unit, tuple, and named variant
grammar, including variant and field decorations and optional commas. The
shared parser reports explicit discriminants as unsupported at `=`. Generic
validation and resolution, enum layout, and lowering are outside this API.
[General file items](rust-general-items.md#accepted-syntax) · [Rust Reference, enumerations](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/enumerations.md)

`Silmaril.Languages.Rust.Frontend.GenericEnumChecks` checks exact ASTs, UTF-8
spans, the original sibling suffix, and diagnostics. These Edition 2024 probes
use the same pinned compiler in pre-expansion parse-only mode.
[Rust 1.85.0 item parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/item.rs)

```sh
set -eu
rustup toolchain install 1.85.0 --profile minimal
rustup run 1.85.0 rustc -vV |
  grep -qx 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'
probe() {
  printf '%s\n' "$1" | RUSTC_BOOTSTRAP=1 rustup run 1.85.0 rustc \
    --edition=2024 --crate-type=lib -Zunpretty=ast-tree -
}

# Both parsers admit these item files.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
#[a] pub(crate) enum r#gen<'a,T,const N: usize> where Box<Vec<T>>: Tr+'a, { #[v] pub U, Tup(#[t] pub Box<Vec<T>>, &'a T,), Rec { #[f] pub β: Vec<T>, }, EmptyT(), EmptyR{} }
enum E<T> { A(T) }
enum Empty<> {} mod m { enum W where u8: Copy, { A } enum Plain {} } enum Z where {}
RS

# Rustc parses these explicit discriminants. The Lean variant grammar defers them.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
enum E<T> { A = 1 }
enum E where { A() = 1 }
enum E<T> where T: Tr { A {} = 1 }
RS

# Both parsers reject these item files.
while IFS= read -r source; do
  if probe "$source" >/dev/null 2>&1; then
    printf 'unexpected rustc parser success: %s\n' "$source" >&2
    exit 1
  fi
done <<'RS'
enum E<T,,U> {}
enum E<T> where T: Tr U: Tr {}
enum E<T> where , {}
enum E<T> where T: Tr
mod m { enum E<T> where T: Tr }
enum E<T>> {}
enum E<T> { A B }
enum E<T> {
RS
```

## Pinned grammar and parser evidence

Rust Reference sources shipped with Rust 1.85.0 at
`b05d56e8dfab65ac842b898ccdac5cd61c163556` include
[generic parameters and where clauses](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/items/generics.md)
and [trait and lifetime bounds](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/trait-bounds.md).
The parser comparison uses
[rustc 1.85.0's generic parser](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/compiler/rustc_parse/src/parser/generics.rs)
with Edition 2024. The pre-expansion AST command allows unresolved names and
declarations whose validity would be rejected by later Rust checks.

```sh
set -eu
rustup toolchain install 1.85.0 --profile minimal
rustup run 1.85.0 rustc -vV |
  grep -qx 'commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688'
probe() {
  printf '%s\n' "$1" | RUSTC_BOOTSTRAP=1 rustup run 1.85.0 rustc \
    --edition=2024 --crate-type=lib -Zunpretty=ast-tree -
}

# Admit via the corresponding Lean prefixes.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
struct S<>;
struct S<'r#gen:'a+'static+,r#type:,const r#where:Box<>,>where {}
struct S<T, 'a, const T: (U,), T>;
struct S<'static, '_>;
struct S<'a:>;
struct S<T:?Tr<U<V,>>> where {}
struct S<T: Tr<<U as Tr>::A>>;
struct S where <T as Tr>::A:(?::Tr<U,>)+'r#gen+, 'a:'_+, { x: T }
struct S where T: Tr, <T>::A: Tr;
struct S where T:, 'a: {}
RS

# Rustc parses these forms, which this Lean fragment defers.
while IFS= read -r source; do probe "$source" >/dev/null; done <<'RS'
struct S<#[cfg(x)] T>;
struct S<T = U, const N: usize = 1>;
struct S<T: for<'a> Tr>;
struct S<T: Tr<Item: Other> + Tr<Item=U>>;
struct S<T: Tr<1> + Tr<'a> + Tr(U)>;
struct S<T: use<T>>;
struct S<T: ~const Tr + !Other>;
struct S where for<'a> T: Tr {}
struct S where T = U {}
type A<T> where T: ?Tr = T;
RS

while IFS= read -r source; do
  if probe "$source" >/dev/null 2>&1; then
    printf 'unexpected rustc parser success: %s\n' "$source" >&2
    exit 1
  fi
done <<'RS'
struct S<,>;
struct S<T,,U>;
struct S<const N::T>;
struct S<'fn>;
struct S<'a: Tr>;
struct S<T: +>;
struct S<T: Tr++>;
struct S<T: ?'a>;
struct S<T: ('a)>;
struct S<T: ?(Tr)>;
struct S<T: (Tr + U)>;
struct S<T: <T as Tr>::A>;
struct S where , {}
struct S where T {}
struct S where T: Tr U: Tr {}
struct S where 'a: 'b + Tr {}
struct S where <T>::A: Tr {}
RS
```

The Lean regressions use kernel-checked reduction over grouped source to check
exact ASTs, original suffixes, and diagnostics.

```sh
lake build --wfail +Silmaril.Languages.Rust.Grammar.GenericsChecks \
  +Silmaril.Languages.Rust.Frontend.GenericStructChecks
```
