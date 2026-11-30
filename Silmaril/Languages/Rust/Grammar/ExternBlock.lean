module

public import Silmaril.Languages.Rust.Syntax.ExternBlock
import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Languages.Rust.Grammar.Parser
import Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Grammar.Visibility.Defs

/-! # Standalone Rust 2024 extern-block grammar

See the [extern-block contract](../../../../docs/projects/rust-extern-blocks.md)
for the supported fragment and the shared item dispatcher seam.
-/

namespace Silmaril.Languages.Rust.Grammar

private def expected (eofByte : Nat) (trees : List TokenTree) (what : String) : Diagnostic :=
  ⟨.parse, .expected, trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none,
    "expected " ++ what⟩

private def unsupported (span : Span) (message : String) : Diagnostic :=
  ⟨.parse, .unsupported, span, none, message⟩

private def parseAbi (trees : List TokenTree) :
    Except Diagnostic (Option ExternAbi × List TokenTree) :=
  match trees with
  | .leaf span (.literal kind spelling) :: rest => do
    -- In lexed tokens an identifier suffix cannot end in a quote or hash.
    let unsuffixed ← match kind with
      | .string => pure (spelling.back == '"')
      | .rawString => pure (spelling.back == '"' || spelling.back == '#')
      | _ => throw (unsupported span "expected a string literal for the extern ABI")
    if unsuffixed then
      return (some ⟨span, spelling⟩, rest)
    throw (unsupported span "an extern ABI string cannot have a suffix")
  | _ => .ok (none, trees)

private def parseForeignFunction (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ForeignDeclaration × Span × List TokenTree) := do
  let (fn, rest) ← Parser.associatedFunctionPrefix eofByte true trees
  match fn.body with
  | .declaration semi =>
    if let some param := fn.header.params.find? (fun p => p.binder.mutability == .mutable) then
      throw (unsupported param.binder.span "patterns are unsupported in foreign parameters")
    return (.function fn.header, semi, rest)
  | .definition openBrace closeBrace _ =>
    throw (unsupported ⟨openBrace.startByte, closeBrace.endByte⟩
      "a foreign function declaration must end with a semicolon")

private def splitForeignStaticMut : List TokenTree → Option Span × List TokenTree
  | .leaf span (.word "mut") :: rest => (some span, rest)
  | trees => (none, trees)

private def parseForeignStatic (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (ForeignDeclaration × Span × List TokenTree) := do
  let (mutSpan, rest) := splitForeignStaticMut trees
  let (name, rest) ← Parser.identPrefix eofByte rest
  if (splitSimplePathSeparator rest).isSome then
    throw (expected eofByte rest ":")
  let .leaf colonSpan (.punct ':' _) :: afterColon := rest
    | throw (expected eofByte rest ":")
  let (ty, rest) ← Parser.typePrefix eofByte afterColon
  let .leaf semiSpan (.punct ';' _) :: suffix := rest
    | throw (expected eofByte rest ";")
  return (.static keywordSpan mutSpan name colonSpan ty, semiSpan, suffix)

private def splitForeignSafety : List TokenTree → Option ForeignSafety × List TokenTree
  | .leaf span (.word "safe") :: rest => (some (.safe span), rest)
  | .leaf span (.word "unsafe") :: rest => (some (.«unsafe» span), rest)
  | trees => (none, trees)

private def parseForeignDeclaration (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ForeignDeclaration × Span × List TokenTree) :=
  match trees with
  | .leaf _ (.word "fn") :: _ => parseForeignFunction eofByte trees
  | .leaf span (.word "static") :: afterStatic => parseForeignStatic eofByte span afterStatic
  | _ => throw (expected eofByte trees "a foreign fn or static declaration")

private def parseForeignItem (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ForeignItem × List TokenTree) := do
  let (outerAttrs, rest) ← ItemSequence.parseOuterAttrs eofByte trees
  let (visibility, rest) ← parseVisibilityPrefix rest
  let start := rest.head?.elim eofByte (·.span.startByte)
  let (safety, rest) := splitForeignSafety rest
  let (declaration, semiSpan, suffix) ← parseForeignDeclaration eofByte rest
  return (⟨⟨start, semiSpan.endByte⟩, outerAttrs, safety, declaration, semiSpan, visibility⟩, suffix)

private def parseForeignItems (eofByte : Nat) :
    Nat → List TokenTree → List ForeignItem → Except Diagnostic (List ForeignItem)
  | _, [], itemsRev => .ok itemsRev.reverse
  | 0, tree :: _, _ => .error (unsupported tree.span "parser recursion budget exhausted")
  | fuel + 1, trees, itemsRev => do
    let (item, rest) ← parseForeignItem eofByte trees
    parseForeignItems eofByte fuel rest (item :: itemsRev)

/-- Parse one undecorated `unsafe extern` block from source-produced grouped
tokens. The closing brace supplies child EOF, and all following siblings are
returned verbatim. `eofByte` is the end of the enclosing sibling region. -/
public def parseExternBlockPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ExternBlock × List TokenTree) := do
  let .leaf unsafeSpan (.word "unsafe") :: afterUnsafe := trees
    | throw (expected eofByte trees "unsafe")
  let .leaf externSpan (.word "extern") :: afterExtern := afterUnsafe
    | throw (expected eofByte afterUnsafe "extern")
  let (abi, rest) ← parseAbi afterExtern
  let .group .brace openBrace closeBrace children :: suffix := rest
    | throw (expected eofByte rest "extern block braces")
  let items ← parseForeignItems closeBrace.startByte children.length children []
  return (⟨⟨unsafeSpan.startByte, closeBrace.endByte⟩, unsafeSpan, externSpan, abi,
    openBrace, closeBrace, items⟩, suffix)

end Silmaril.Languages.Rust.Grammar
