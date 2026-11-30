module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Defs
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Defs
import all Silmaril.Languages.Rust.Grammar.ExternBlock
import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Grammar.Visibility.Thms

public section

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

private theorem parseAbi_sound {trees rest : List TokenTree} {abi : Option ExternAbi}
    (h : parseAbi trees = .ok (abi, rest)) :
    ∃ tokens, ExternAbiTokens tokens abi ∧ trees = tokens ++ rest := by
  unfold parseAbi at h
  split at h
  · rename_i span kind spelling suffix
    cases kind <;> simp only [bind, Except.bind, pure, Except.pure, throw] at h
    case string =>
      split at h
      · rename_i quote
        cases h
        exact ⟨_, .ordinary (by simpa using quote), rfl⟩
      · contradiction
    case rawString =>
      split at h
      · rename_i ending
        cases h
        exact ⟨_, .raw (by simpa using ending), rfl⟩
      · contradiction
    all_goals contradiction
  · cases h
    exact ⟨[], .omitted, rfl⟩

private theorem parseAbi_complete {tokens children rest : List TokenTree}
    {abi : Option ExternAbi} {openBrace closeBrace : Span} (h : ExternAbiTokens tokens abi) :
    parseAbi (tokens ++ .group .brace openBrace closeBrace children :: rest) =
      .ok (abi, .group .brace openBrace closeBrace children :: rest) := by
  cases h with
  | omitted => rfl
  | ordinary quote =>
    simp [parseAbi, bind, Except.bind, pure, Except.pure, String.back] at quote ⊢
    exact quote
  | raw ending =>
    rcases ending with quote | hash <;>
      simp_all [parseAbi, bind, Except.bind, pure, Except.pure, String.back]

private theorem noSeparator_iff {trees : List TokenTree} :
    (splitSimplePathSeparator trees).isSome = false ↔
      ¬ ∃ span rest, SimplePathSeparator trees span rest := by
  constructor
  · rintro h ⟨_, _, separator⟩
    cases separator
    contradiction
  · intro h
    unfold splitSimplePathSeparator
    split
    · unfold pathSeparatorSpan
      split
      · exact False.elim (h ⟨_, _, .colons⟩)
      · rfl
    · rfl

private theorem immutableParams_iff {header : AssociatedFnHeader} :
    (header.params.find? (fun p => p.binder.mutability == .mutable)) = none ↔
      ∀ param ∈ header.params, param.binder.mutability ≠ .mutable := by
  simp [List.find?_eq_none]

private theorem parseForeignFunction_sound {eofByte : Nat} {keywordSpan semi : Span}
    {trees rest : List TokenTree} {declaration : ForeignDeclaration}
    (h : parseForeignFunction eofByte (.leaf keywordSpan (.word "fn") :: trees) =
      .ok (declaration, semi, rest)) :
    ForeignDeclarationPrefix productionForeignMemberGrammar eofByte
      (.leaf keywordSpan (.word "fn") :: trees) declaration semi rest := by
  unfold parseForeignFunction at h
  cases parsed : Parser.associatedFunctionPrefix eofByte true
      (.leaf keywordSpan (.word "fn") :: trees) with
  | error => simp [parsed, bind, Except.bind] at h
  | ok result =>
    obtain ⟨fn, suffix⟩ := result
    simp only [parsed, bind, Except.bind] at h
    cases body : fn.body with
    | definition => simp [body, throw] at h
    | declaration =>
      simp only [body] at h
      split at h
      · contradiction
      · rename_i noMutable
        cases h
        refine .function parsed body (immutableParams_iff.mp ?_)
        cases found : fn.header.params.find? (fun p => p.binder.mutability == .mutable) with
        | none => rfl
        | some param => exact False.elim (noMutable param found)

private theorem parseForeignFunction_complete {eofByte : Nat} {keywordSpan semi : Span}
    {trees rest : List TokenTree} {fn : AssociatedFn}
    (parsed : productionForeignMemberGrammar.associatedFn eofByte
      (.leaf keywordSpan (.word "fn") :: trees) fn rest)
    (body : fn.body = .declaration semi)
    (immutable : ∀ p ∈ fn.header.params, p.binder.mutability ≠ .mutable) :
    parseForeignFunction eofByte (.leaf keywordSpan (.word "fn") :: trees) =
      .ok (.function fn.header, semi, rest) := by
  simp only [productionForeignMemberGrammar] at parsed
  simp [parseForeignFunction, parsed, body, bind, Except.bind, pure, Except.pure,
    immutableParams_iff.mpr immutable]

private theorem splitForeignStaticMut_sound {trees : List TokenTree} :
    ForeignStaticMutPrefix trees (splitForeignStaticMut trees).1 (splitForeignStaticMut trees).2 := by
  unfold splitForeignStaticMut
  split
  · exact .written
  · rename_i noMut
    exact .omitted (by rintro ⟨span, rest, rfl⟩; exact noMut span rest rfl)

private theorem splitForeignStaticMut_complete {trees rest : List TokenTree} {mutSpan : Option Span}
    (h : ForeignStaticMutPrefix trees mutSpan rest) :
    splitForeignStaticMut trees = (mutSpan, rest) := by
  cases h with
  | written => rfl
  | omitted noMut =>
    unfold splitForeignStaticMut
    split
    · exact False.elim (noMut ⟨_, _, rfl⟩)
    · rfl

private theorem parseForeignStatic_sound {eofByte : Nat} {keywordSpan semi : Span}
    {trees rest : List TokenTree} {declaration : ForeignDeclaration}
    (h : parseForeignStatic eofByte keywordSpan trees = .ok (declaration, semi, rest)) :
    ForeignDeclarationPrefix productionForeignMemberGrammar eofByte
      (.leaf keywordSpan (.word "static") :: trees) declaration semi rest := by
  unfold parseForeignStatic at h
  have mutability := splitForeignStaticMut_sound (trees := trees)
  cases selected : splitForeignStaticMut trees with
  | mk mutSpan nameInput =>
    simp only [selected] at h mutability
    cases identResult : Parser.identPrefix eofByte nameInput with
    | error => simp [identResult, bind, Except.bind] at h
    | ok result =>
      obtain ⟨name, afterName⟩ := result
      simp only [identResult, bind, Except.bind] at h
      split at h
      · contradiction
      · rename_i notJoint
        split at h
        · rename_i colonSpan colonSpacing afterColon
          cases typeResult : Parser.typePrefix eofByte afterColon with
          | error => simp [typeResult] at h
          | ok result =>
            obtain ⟨ty, afterType⟩ := result
            simp only [typeResult] at h
            split at h
            · cases h
              exact .static mutability identResult (noSeparator_iff.mp (by simpa using notJoint))
                typeResult
            · contradiction
        · contradiction

private theorem parseForeignStatic_complete {eofByte : Nat} {keywordSpan colon semi : Span}
    {trees nameInput typeInput rest : List TokenTree} {mutSpan : Option Span} {name : Ident}
    {ty : Ty} {colonSpacing semiSpacing : Spacing}
    (mutability : ForeignStaticMutPrefix trees mutSpan nameInput)
    (identifier : productionForeignMemberGrammar.ident eofByte nameInput name
      (.leaf colon (.punct ':' colonSpacing) :: typeInput))
    (singleColon : ¬ ∃ span suffix,
      SimplePathSeparator (.leaf colon (.punct ':' colonSpacing) :: typeInput) span suffix)
    (type : productionForeignMemberGrammar.ty eofByte typeInput ty
      (.leaf semi (.punct ';' semiSpacing) :: rest)) :
    parseForeignStatic eofByte keywordSpan trees = .ok (.static keywordSpan mutSpan name colon ty, semi, rest) := by
  simp only [productionForeignMemberGrammar] at identifier type
  have noJoint := noSeparator_iff.mpr singleColon
  simp [parseForeignStatic, splitForeignStaticMut_complete mutability, identifier, type, noJoint,
    bind, Except.bind, pure, Except.pure]

private theorem parseForeignDeclaration_sound {eofByte : Nat} {trees rest : List TokenTree}
    {declaration : ForeignDeclaration} {semi : Span}
    (h : parseForeignDeclaration eofByte trees = .ok (declaration, semi, rest)) :
    ForeignDeclarationPrefix productionForeignMemberGrammar eofByte trees declaration semi rest := by
  unfold parseForeignDeclaration at h
  split at h
  · exact parseForeignFunction_sound h
  · exact parseForeignStatic_sound h
  · contradiction

private theorem parseForeignDeclaration_complete {eofByte : Nat} {trees rest : List TokenTree}
    {declaration : ForeignDeclaration} {semi : Span}
    (h : ForeignDeclarationPrefix productionForeignMemberGrammar eofByte trees declaration semi rest) :
    parseForeignDeclaration eofByte trees = .ok (declaration, semi, rest) := by
  cases h with
  | function parsed body immutable => exact parseForeignFunction_complete parsed body immutable
  | static mutability identifier singleColon type =>
    exact parseForeignStatic_complete mutability identifier singleColon type

private theorem splitForeignSafety_sound {trees : List TokenTree} :
    ∃ tokens, ForeignSafetyTokens tokens (splitForeignSafety trees).1 ∧
      trees = tokens ++ (splitForeignSafety trees).2 := by
  unfold splitForeignSafety
  split
  · exact ⟨_, .safe, rfl⟩
  · exact ⟨_, .«unsafe», rfl⟩
  · exact ⟨[], .omitted, rfl⟩

private theorem splitForeignSafety_complete {eofByte : Nat} {tokens trees rest : List TokenTree}
    {safety : Option ForeignSafety} {declaration : ForeignDeclaration} {semi : Span}
    (h : ForeignSafetyTokens tokens safety)
    (written : ForeignDeclarationPrefix productionForeignMemberGrammar eofByte trees declaration semi rest) :
    splitForeignSafety (tokens ++ trees) = (safety, trees) := by
  cases h with
  | omitted => cases written <;> rfl
  | safe => rfl
  | «unsafe» => rfl

private theorem parseForeignItem_sound {eofByte : Nat} {trees rest : List TokenTree}
    {item : ForeignItem} (h : parseForeignItem eofByte trees = .ok (item, rest)) :
    ForeignItemPrefix productionForeignMemberGrammar eofByte trees item rest := by
  unfold parseForeignItem at h
  cases attrsResult : ItemSequence.parseOuterAttrs eofByte trees with
  | error => simp [attrsResult, bind, Except.bind] at h
  | ok result =>
    obtain ⟨attrs, afterAttrs⟩ := result
    simp only [attrsResult, bind, Except.bind] at h
    cases visResult : parseVisibilityPrefix afterAttrs with
    | error => simp [visResult] at h
    | ok result =>
      obtain ⟨visibility, afterVisibility⟩ := result
      simp only [visResult] at h
      have writtenVisibility := parseVisibilityPrefix_sound visResult
      have writtenSafety := splitForeignSafety_sound (trees := afterVisibility)
      cases selected : splitForeignSafety afterVisibility with
      | mk safety afterSafety =>
        simp only [selected] at h writtenSafety
        cases parsed : parseForeignDeclaration eofByte afterSafety with
        | error => simp [parsed] at h
        | ok result =>
          obtain ⟨declaration, semi, suffix⟩ := result
          simp only [parsed] at h
          cases h
          obtain ⟨tokens, qualifier, rfl⟩ := writtenSafety
          exact .item attrsResult writtenVisibility qualifier (parseForeignDeclaration_sound parsed)

private theorem parseForeignItem_complete {eofByte : Nat} {trees rest : List TokenTree}
    {item : ForeignItem} (h : ForeignItemPrefix productionForeignMemberGrammar eofByte trees item rest) :
    parseForeignItem eofByte trees = .ok (item, rest) := by
  cases h with
  | item attributes visibility qualifier written =>
    simp only [productionForeignMemberGrammar] at attributes
    simp [parseForeignItem, attributes, parseVisibilityPrefix_complete visibility,
      splitForeignSafety_complete qualifier written,
      parseForeignDeclaration_complete written, bind, Except.bind, pure, Except.pure]

private theorem parseForeignItems_sound {eofByte budget : Nat} {trees : List TokenTree}
    {acc items : List ForeignItem} (h : parseForeignItems eofByte budget trees acc = .ok items) :
    ∃ members, ForeignMembers productionForeignMemberGrammar eofByte budget trees members ∧
      items = acc.reverse ++ members := by
  induction budget generalizing trees acc items with
  | zero =>
    cases trees with
    | nil => cases h; exact ⟨[], .nil, by simp⟩
    | cons => contradiction
  | succ budget ih =>
    cases trees with
    | nil => cases h; exact ⟨[], .nil, by simp⟩
    | cons first trees =>
      simp only [parseForeignItems] at h
      cases parsed : parseForeignItem eofByte (first :: trees) with
      | error => simp [parsed, bind, Except.bind] at h
      | ok result =>
        obtain ⟨item, rest⟩ := result
        simp only [parsed, bind, Except.bind] at h
        obtain ⟨members, tail, rfl⟩ := ih h
        exact ⟨item :: members, .cons (parseForeignItem_sound parsed) tail, by simp⟩

private theorem parseForeignItems_complete {eofByte budget : Nat} {trees : List TokenTree}
    {items : List ForeignItem}
    (h : ForeignMembers productionForeignMemberGrammar eofByte budget trees items)
    (acc : List ForeignItem) :
    parseForeignItems eofByte budget trees acc = .ok (acc.reverse ++ items) := by
  induction h generalizing acc with
  | nil => simp [parseForeignItems]
  | cons head _ ih =>
    simp [parseForeignItems, parseForeignItem_complete head, bind, Except.bind, ih]

theorem parseExternBlockPrefix_sound {eofByte : Nat} {trees rest : List TokenTree}
    {block : ExternBlock} (h : parseExternBlockPrefix eofByte trees = .ok (block, rest)) :
    ExternBlockPrefix productionForeignMemberGrammar trees block rest := by
  unfold parseExternBlockPrefix at h
  split at h
  · split at h
    · rename_i externSpan afterExtern
      cases parsedAbi : parseAbi afterExtern with
      | error => simp [parsedAbi, bind, Except.bind] at h
      | ok result =>
        obtain ⟨abi, afterAbi⟩ := result
        simp only [parsedAbi, bind, Except.bind] at h
        split at h
        · rename_i openBrace closeBrace children suffix
          cases parsedBody : parseForeignItems closeBrace.startByte children.length children [] with
          | error => simp [parsedBody] at h
          | ok items =>
            simp only [parsedBody] at h
            cases h
            obtain ⟨tokens, writtenAbi, rfl⟩ := parseAbi_sound parsedAbi
            obtain ⟨members, body, rfl⟩ := parseForeignItems_sound parsedBody
            exact .block writtenAbi body
        · contradiction
    · contradiction
  · contradiction

theorem parseExternBlockPrefix_complete {eofByte : Nat} {trees rest : List TokenTree}
    {block : ExternBlock} (h : ExternBlockPrefix productionForeignMemberGrammar trees block rest) :
    parseExternBlockPrefix eofByte trees = .ok (block, rest) := by
  cases h with
  | block writtenAbi body =>
    simp [parseExternBlockPrefix, parseAbi_complete writtenAbi, parseForeignItems_complete body [],
      bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Rust.Grammar
