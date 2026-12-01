# Checked parsing index

[ParsingIndex.Checks](../../Silmaril/Formats/ParsingIndex/Checks.lean) checks
the Formats paths below with anonymous examples using public theorem headers.
The binary integer path has its own [FixedInt checks](../../tests/parse/FixedInt.lean).
For project-wide guidance on choosing carriers, parsers, and numeric domains,
see the [Silmaril conventions](../conventions/README.md).

| Public import | Checked path | Domain |
| --- | --- | --- |
| [Silmaril.Formats.Tokenization.Literal.Thms](../../Silmaril/Formats/Tokenization/Literal/Thms.lean) | `CharTrie.lookup_lower_utf8` and `ByteTrie.lookup_toFunctional` identify the results of character, lowered byte, and functional byte lookup. | The key is the UTF-8 encoding of a complete string. |
| [Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms](../../Silmaril/Formats/Tokenization/Vocabulary/Parse/Thms.lean) | `lookup?_embed`, `lookupNat?_create?` and `decodeNat?_erase` connect a successful typed lookup to the Nat interface. `parse_embed`, `locate_map` and `parse_slice` recover the spelling at an embedded piece's byte interval. | The inclusion preserves catalog rows. Lookup uses one fixed namespace and starts from a hit. The slice uses a supplied segmentation by nonempty ordinary pieces, and an occurrence in its located list. |
| [Silmaril.Formats.Tokenization.Vocabulary.Densify.Thms](../../Silmaril/Formats/Tokenization/Vocabulary/Densify/Thms.lean) | `lookupNat?_densify` and `decodeNat?_toDenseNat?` give the same lookup-then-decode result before and after densification. | One checked catalog and one namespace. Dense IDs are zero-based row positions. The equation includes misses. |
| [Silmaril.Formats.Tokenization.Vocabulary.Restriction.Thms](../../Silmaril/Formats/Tokenization/Vocabulary/Restriction/Thms.lean) | `parse_inf_iff` gives a parse of the meet iff the two restrictions accept one common list of pieces on the same bytes. | Both restrictions select IDs of the same ambient catalog. |
| [Silmaril.Formats.Grammar.Prefix.Thms](../../Silmaril/Formats/Grammar/Prefix/Thms.lean) | `orElse_models` and `observe_iff` convert the observed right-branch success to the ordered relation and an exact input split. The fixture consumes `=>` from `=>0` at relative byte offset 2 after `:` fails. | A concrete ordered `Option` choice over byte lists, with `0` left as the remainder. |
| [Silmaril.Formats.Grammar.Alphabet.Prefix.Thms](../../Silmaril/Formats/Grammar/Alphabet/Prefix/Thms.lean) | `oneOrMoreBytes_eq_some_iff` connects a successful parse to an exact split, a regex match of the consumed word and a greedy stop. `oneOrMoreBytes_progress` gives a strictly shorter suffix. | A class on checked ASCII. The suffix is empty or its first byte fails the class. Singleton byte and scalar regex membership agree at the same numeric code point. |
| [Silmaril.Formats.Grammar.C.Word.Thms](../../Silmaril/Formats/Grammar/C/Word/Thms.lean) | `observe_iff` gives the exact split and relative stop of a maximal ASCII word. Its kind is keyword iff the whole spelling is in the selected edition's inventory. | One word at a supplied, preprocessing-resolved token boundary, with ASCII letters or underscore at the start and decimal digits also allowed in the continuation. Editions are C99, C11 and C17. |
| [Silmaril.Parse.ByteParse.FixedInt.Thms](../../Silmaril/Parse/ByteParse/FixedInt/Thms.lean) | `encode_unsigned`, `unsigned_prefix` and `unsigned_exact` give the encoded word at cursor `width` for any suffix. `runAll` returns the word if the suffix is empty and reports `.trailing` at `width` with a nonempty suffix. | One endianness, an octet count `width` and a `BitVec (8 * width)`, starting at byte 0 in the full window. |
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

Projecting each restriction to a language of byte strings allows two
different parse witnesses for the same input. The restriction examples
admit `AB` as `A` then `B` on one side and as a single piece on the other,
with no parse of `AB` in the meet. The join can choose a side per piece.
Relational inclusion preserves the mapped witnesses. For deterministic
literal scanning, `scanChars_extension` guarantees agreement given lookup
inclusion and preserved queried misses. The checked `>=` example changes
the scan by adding a previously missing longer spelling.
[Restriction examples](../../Silmaril/Formats/Tokenization/Vocabulary/Restriction/Examples.lean),
[Scanner agreement](../../Silmaril/Formats/Tokenization/Literal/Scanner/Thms.lean)

```mermaid
flowchart LR
    obs["observe on =>0 returns =>, 2, 0"] -->|orElse_models and observe_iff| spec["Spec.orElse and exact split"]
    run["ASCII class oneOrMoreBytes succeeds"] -->|oneOrMoreBytes_eq_some_iff| split["Exact split, matching word, greedy stop"]
    run -->|oneOrMoreBytes_progress| progress["Strictly shorter suffix"]
    lexer["RFC decimal? accepts characters"] -->|parse_isSome_iff_decimal| cst["Token.parse? returns CST on UTF-8 bytes"]
    cst -->|render_parse| render["Original UTF-8 bytes"]
    cst -->|denote_parse| value["Exact rational value"]
```

Run the warning-fatal scoped checks from the repository root.

```sh
lake build --wfail +Silmaril.Formats.ParsingIndex.Checks \
  +Silmaril.Parse.ByteParse.FixedInt.Thms +Silmaril.Prelude.Bytes.Thms +Silmaril.Crypto.Word
lake env lean -DautoImplicit=false -DwarningAsError=true tests/parse/FixedInt.lean
```

The [coverage ledger](standard-parsing-prelude.md) records the merged
interfaces and the remaining work on parser policies and standards coverage.
