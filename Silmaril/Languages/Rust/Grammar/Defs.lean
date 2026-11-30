module

public import Silmaril.Languages.Rust.Grammar.FnTypeParams
public import Silmaril.Languages.Rust.Syntax.AssociatedFunction.Defs
import Silmaril.Languages.Rust.Grammar.Parser

/-!
# Rust 2024 v1 token grammar

The entry points consume balanced, source-ordered token trees. The trusted
input contract is the grouping contract in `Token.Defs`: lexical spellings,
punctuation adjacency, delimiter pairs, and half-open UTF-8 spans come from
the caller. Explicit tree inputs are also useful for fixtures.

Free functions have ordered type parameters and named term parameters. Types
include unit, parenthesized types, tuples, slices, arrays with one unsuffixed
decimal length token, raw pointers, references (with optional ordinary, raw,
static, or placeholder lifetimes), and paths with direct or turbofish angle type
arguments on each segment. Expression paths require turbofish arguments.
Both path productions admit a leading joint `::` and `crate`, `self`, `super`,
and `Self` as segments.
Rooted paths and paths with keyword segments use `SourcePath`. It preserves the
root, connectors, keyword category, and punctuation for every written angle
clause. Unrooted identifier-only paths retain their original single- or
multi-segment AST. `QualifiedPath` preserves `<Ty>` or `<Ty as TraitPath>` and
one or more following `::` steps. The trait path uses type argument syntax,
and the steps use the surrounding type or expression context. Calls retain the
unresolved callee. Other expressions include unsuffixed decimal integer leaves
and unsuffixed base-prefixed integers and decimal floats. The latter preserve
their token kind, spelling and span without value decoding. Expressions also
include unit and parentheses,
postfix calls and method calls (with optional `::<...>` type arguments),
blocks, ordinary borrows, raw borrows with a written `const` or `mut`,
dereferences, and plain right-associative assignment. A block admits empty
statements, initialized named `let` bindings, semicolon-terminated expressions,
and a final expression.
An explicit unit tail remains distinct from the absence of a tail.
Raw borrows accept a prefix operand from the expression fragment. They preserve
the operator spans and leave classification of the operand as a place to later
stages.

The profile leaves out semicolon-free block statements before another statement
or tail, generalized patterns, qualifiers, attributes, bounds, where clauses,
lifetime/const parameters and arguments, field access, and other
type/expression forms. Path parsing reports `unsupported` for
`$crate`, parenthesized type path arguments, and
recognizable lifetime and const argument spellings.
An identifier used as a generic argument remains type-shaped syntax. Resolving
whether it names a type or a const requires name resolution. Associated argument
bindings and bounds, macro suffixes, and other unrecognized syntax fail through
the normal expected-token or trailing-input diagnostics. Keyword position,
root legality, and generic arguments on keywords are preserved as written.
Their legality, Unicode equivalence for names, type checking, and assignment
place validation belong to later stages. Parameter lists reject repeated
spellings after stripping `r#`.

Grammar references use the Rust 1.85.0 Reference snapshot pinned in
`Source.Defs`, particularly the chapters on identifiers, keywords, functions,
generics, paths, reference types, statements, and operator expressions.
-/

public section

namespace Silmaril.Languages.Rust.Grammar

/-- Parse the optional function type-parameter clause, returning the identifiers
in source order and the unconsumed trees. The tree input follows the
`TokenStream` contract. `fuel` is the comma-list recursion budget, and
`eofByte` supplies the location for diagnostics at EOF. -/
def parseFnTypeParams (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (List Ident × List TokenTree) :=
  Parser.fnTypeParams fuel eofByte trees

/-- Parse one free function starting at `fn`, leaving its following sibling trees
unconsumed. The trees and `eofByte` follow the `TokenStream` source contract. -/
def parseFnPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (FnItem × List TokenTree) :=
  Parser.functionPrefix eofByte trees

/-- Parse one nongeneric associated function starting at `fn`, leaving its
following siblings unconsumed. Use the start of the containing closing brace
as `eofByte`. Set `allowDeclaration` for trait signatures ending in `;`. -/
def parseAssociatedFnPrefix (eofByte : Nat) (allowDeclaration : Bool)
    (trees : List TokenTree) : Except Diagnostic (AssociatedFn × List TokenTree) :=
  Parser.associatedFunctionPrefix eofByte allowDeclaration trees

/-- Parse one identifier with the same rules as function names. Leave the
following sibling trees unconsumed. -/
def parseIdentPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Ident × List TokenTree) :=
  Parser.identPrefix eofByte trees

/-- Parse one unqualified source path and return its original remaining siblings.
The context controls angle argument syntax. A following macro suffix or an
expression call group stays in the suffix. Use the original EOF byte or the
closing delimiter's start byte. -/
def parsePathPrefix (context : PathContext) (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (SourcePath Ty × List TokenTree) :=
  Parser.pathPrefix context eofByte trees

/-- Parse a `<Ty>` or `<Ty as TraitPath>` qualification followed by one or
more `::` steps, leaving the original remaining siblings. The trait path uses
type syntax and `context` controls the arguments in the steps. Use the original
EOF byte or the closing delimiter's start byte. -/
def parseQualifiedPathPrefix (context : PathContext) (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (QualifiedPath Ty × List TokenTree) :=
  Parser.qualifiedPathPrefix context eofByte trees

/-- Parse one type in the same fragment as function signatures, leaving its
following sibling trees unconsumed. Use the original EOF byte at file level or
the closing delimiter's start byte inside a group. -/
def parseTyPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Ty × List TokenTree) :=
  Parser.typePrefix eofByte trees

/-- Parse a complete file from explicit trees and an original-source EOF byte offset.
The caller supplies the lexical, grouping, and span guarantees of `TokenStream`. -/
def parseFileTrees (eofByte : Nat) (trees : List TokenTree) : Except Diagnostic File :=
  Parser.file eofByte trees

/-- Parse all items from a grouped Rust 2024 v1 source stream. -/
def parseFile (stream : TokenStream) : Except Diagnostic File :=
  match stream.profile with
  | .rust2024V1 => parseFileTrees stream.eofByte stream.trees

/-- Parse one complete expression in expression context. The tree input follows
the same contract as `parseFileTrees`. -/
def parseExprTrees (eofByte : Nat) (trees : List TokenTree) : Except Diagnostic Expr :=
  (Parser.expression eofByte trees).map Subtype.val

/-- Parse one complete expression from a grouped Rust 2024 v1 stream. -/
def parseExpr (stream : TokenStream) : Except Diagnostic Expr :=
  match stream.profile with
  | .rust2024V1 => parseExprTrees stream.eofByte stream.trees

end Silmaril.Languages.Rust.Grammar
