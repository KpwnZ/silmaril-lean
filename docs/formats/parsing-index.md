# Checked parsing index

[ParsingIndex.Checks](../../Silmaril/Formats/ParsingIndex/Checks.lean) checks
the paths below together through four public headers in the Formats region.
Import the header for the interface you need. The check module contains
anonymous examples, and the headers contain the reusable theorems.

| Public import | Checked path | Domain |
| --- | --- | --- |
| [Silmaril.Formats.Tokenization.Literal.Thms](../../Silmaril/Formats/Tokenization/Literal/Thms.lean) | `CharTrie.lookup_lower_utf8` and `ByteTrie.lookup_toFunctional` identify the results of character, lowered byte, and functional byte lookup. | The key is the UTF-8 encoding of a complete string. |
| [Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms](../../Silmaril/Formats/Tokenization/Vocabulary/Parse/Thms.lean) | `lookup?_embed`, `lookupNat?_create?` and `decodeNat?_erase` connect a successful typed lookup to the Nat interface. `parse_embed`, `locate_map` and `parse_slice` recover the spelling at an embedded piece's byte interval. | The inclusion preserves catalog rows. Lookup uses one fixed namespace and starts from a hit. The slice uses a supplied segmentation by nonempty ordinary pieces, and an occurrence in its located list. |
| [Silmaril.Formats.Grammar.Prefix.Thms](../../Silmaril/Formats/Grammar/Prefix/Thms.lean) | `orElse_models` and `observe_iff` convert the observed right-branch success to the ordered relation and an exact input split. The fixture consumes `=>` from `=>0` at relative byte offset 2 after `:` fails. | A concrete ordered `Option` choice over byte lists, with `0` left as the remainder. |
| [Silmaril.Formats.JsonNumbers.Token.Thms](../../Silmaril/Formats/JsonNumbers/Token/Thms.lean) | `parse_isSome_iff_decimal`, `render_parse` and `denote_parse` take acceptance by the RFC decimal lexer hook to a CST with the original bytes and exact rational denotation. | One entire RFC 8259 number token, supplied as UTF-8 encoded characters. |

Single arrows into the same vocabulary result show joint premises.
The double arrow marks the symmetric lookup equality between typed lookup
and Nat lookup followed by `create?`.

```mermaid
flowchart LR
    chars["CharTrie.lookup key"] -->|lookup_lower_utf8| bytes["lower.lookup (utf8 key)"]
    bytes -->|lookup_toFunctional| functional["lower.toFunctional.lookup (utf8 key)"]
    hit["Small typed lookup hit"] -->|lookup?_embed| embedded["Large typed lookup hit"]
    inclusion["Row-preserving inclusion"] --> embedded
    embedded <-->|"lookupNat?_create? (symmetric agreement)"| nat["Large Nat lookup bound to create?"]
    hit -->|lookup?_eq_some_iff| smallDecode["Small typed decode returns the original spelling"]
    smallDecode -->|decode?_embed| largeDecode["Large typed decode of the embedded ID returns the same spelling"]
    inclusion --> largeDecode
    largeDecode -->|"decodeNat?_erase and erase_embed"| decode["Large Nat decode of the original ID returns the same spelling"]
    parse["Small parse and located piece"] -->|parse_embed and locate_map| span["Embedded parse and located piece"]
    inclusion --> span
    span -->|parse_slice| slice["Original input slice"]
```

```mermaid
flowchart LR
    obs["observe on =>0 returns =>, 2, 0"] -->|orElse_models and observe_iff| spec["Spec.orElse and exact split"]
    lexer["RFC decimal? accepts characters"] -->|parse_isSome_iff_decimal| cst["Token.parse? returns CST on UTF-8 bytes"]
    cst -->|render_parse| render["Original UTF-8 bytes"]
    cst -->|denote_parse| value["Exact rational value"]
```

Run the warning-fatal scoped check from the repository root.

```sh
lake build --wfail +Silmaril.Formats.ParsingIndex.Checks
```

The [coverage ledger](standard-parsing-prelude.md) records the merged
interfaces and the remaining work on parser policies and standards coverage.
