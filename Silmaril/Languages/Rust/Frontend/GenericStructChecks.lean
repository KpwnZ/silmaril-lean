module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.MacroInvocation
import all Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

/-! # Rust 2024 named-field struct generics through the shared item frontend -/

namespace Silmaril.Languages.Rust.Frontend

set_option maxRecDepth 4096

@[local cbv_eval] private theorem lifetimeSpelling (text : String) :
    (text.drop 1).toString = String.ofList (text.toList.drop 1) := by
  apply String.toList_inj.mp
  simp [String.Slice.toString_eq, String.toList_copy_drop]

private def identAt (start stop : Nat) (text : String) : Ident :=
  ⟨⟨start, stop⟩, text, false⟩

private def typeAt (start stop : Nat) (text : String) : Ty :=
  .path ⟨start, stop⟩ (identAt start stop text) []

private def traitAt (start stop : Nat) (text : String) : GenericSpelling (SourcePath Ty) :=
  ⟨⟨⟨start, stop⟩, none, ⟨.ident (identAt start stop text), none⟩, []⟩,
    [.leaf ⟨start, stop⟩ (.word text)]⟩

private def bareAttr (start : Nat) (text : String) : Attribute :=
  let nameSpan : Span := ⟨start + 2, start + 3⟩
  ⟨⟨start, start + 4⟩, ⟨start, start + 1⟩, .outer, ⟨start + 1, start + 2⟩,
    ⟨start + 3, start + 4⟩, none, ⟨nameSpan, none, ⟨nameSpan, text⟩, []⟩, .bare⟩

private def decoratedSource :=
  "#[a] pub(crate) struct r#gen<'a:'static,T:(?Tr)+'a,const N:Box<Vec<T>>,> " ++
  "where T:Tr+'a,'a:'static+, { #[f] pub β: Box<T>, }"

private def decoratedParams : GenericParams :=
  ⟨⟨28, 72⟩, ⟨28, 29⟩,
    [⟨.lifetime ⟨29, 39⟩ ⟨⟨29, 31⟩, "a"⟩
        (some ⟨⟨31, 39⟩, ⟨31, 32⟩, [⟨⟨⟨32, 39⟩, "static"⟩, none⟩]⟩), some ⟨39, 40⟩⟩,
     ⟨.type ⟨40, 50⟩ (identAt 40 41 "T") (some ⟨⟨41, 50⟩, ⟨41, 42⟩,
        [⟨.trait ⟨⟨42, 47⟩, some (⟨42, 43⟩, ⟨46, 47⟩), some ⟨43, 44⟩, traitAt 44 46 "Tr"⟩,
            some ⟨47, 48⟩⟩,
         ⟨.lifetime ⟨⟨48, 50⟩, "a"⟩, none⟩]⟩), some ⟨50, 51⟩⟩,
     ⟨.const ⟨51, 70⟩ ⟨51, 56⟩ (identAt 57 58 "N") ⟨58, 59⟩
        ⟨.path ⟨59, 70⟩ (identAt 59 62 "Box")
            [.path ⟨63, 69⟩ (identAt 63 66 "Vec") [typeAt 67 68 "T"]],
          [.leaf ⟨59, 62⟩ (.word "Box"), .leaf ⟨62, 63⟩ (.punct '<' .alone),
           .leaf ⟨63, 66⟩ (.word "Vec"), .leaf ⟨66, 67⟩ (.punct '<' .alone),
           .leaf ⟨67, 68⟩ (.word "T"), .leaf ⟨68, 69⟩ (.punct '>' .joint),
           .leaf ⟨69, 70⟩ (.punct '>' .joint)]⟩, some ⟨70, 71⟩⟩],
    ⟨71, 72⟩⟩

private def decoratedWhere : WhereClause :=
  ⟨⟨73, 99⟩, ⟨73, 78⟩,
    [⟨.type ⟨79, 86⟩ ⟨typeAt 79 80 "T", [.leaf ⟨79, 80⟩ (.word "T")]⟩
        ⟨⟨80, 86⟩, ⟨80, 81⟩,
          [⟨.trait ⟨⟨81, 83⟩, none, none, traitAt 81 83 "Tr"⟩, some ⟨83, 84⟩⟩,
           ⟨.lifetime ⟨⟨84, 86⟩, "a"⟩, none⟩]⟩, some ⟨86, 87⟩⟩,
     ⟨.lifetime ⟨87, 98⟩ ⟨⟨87, 89⟩, "a"⟩
        ⟨⟨89, 98⟩, ⟨89, 90⟩, [⟨⟨⟨90, 97⟩, "static"⟩, some ⟨97, 98⟩⟩]⟩, some ⟨98, 99⟩⟩]⟩

private def decoratedStruct : Decorated Item :=
  ⟨⟨[bareAttr 0 "a"], some (.restricted ⟨5, 8⟩ ⟨8, 9⟩ .crate ⟨9, 14⟩ ⟨14, 15⟩)⟩,
    .genericStructItem ⟨⟨16, 124⟩, ⟨16, 22⟩, ⟨⟨23, 28⟩, "gen", true⟩, some decoratedParams,
      some decoratedWhere, ⟨100, 101⟩, ⟨123, 124⟩,
      [⟨⟨[bareAttr 102 "f"], some (.pub ⟨107, 110⟩)⟩,
        ⟨⟨111, 121⟩, identAt 111 113 "β", ⟨113, 114⟩,
          .path ⟨115, 121⟩ (identAt 115 118 "Box") [typeAt 119 120 "T"], some ⟨121, 122⟩⟩⟩]⟩⟩

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← tokenize source
  Grammar.parseItemPrefix stream.eofByte stream.trees

example : itemPrefix (decoratedSource ++ " next![];") = .ok
    (decoratedStruct,
      [.leaf ⟨125, 129⟩ (.word "next"), .leaf ⟨129, 130⟩ (.punct '!' .alone),
       .group .bracket ⟨130, 131⟩ ⟨131, 132⟩ [], .leaf ⟨132, 133⟩ (.punct ';' .alone)]) := by cbv

example : decoratedStruct.value.span = ⟨16, 124⟩ := rfl

example : parseItemFile "struct Empty<> {} mod m { struct W where u8: Copy, {} struct Tail; } struct Last {}" =
    .ok ⟨⟨0, 83⟩, [],
      [⟨⟨[], none⟩, .genericStructItem ⟨⟨0, 17⟩, ⟨0, 6⟩, identAt 7 12 "Empty",
        some ⟨⟨12, 14⟩, ⟨12, 13⟩, [], ⟨13, 14⟩⟩, none, ⟨15, 16⟩, ⟨16, 17⟩, []⟩⟩,
       ⟨⟨[], none⟩, .modItem ⟨⟨18, 68⟩, ⟨18, 21⟩, identAt 22 23 "m",
        .inline ⟨24, 25⟩ ⟨67, 68⟩ []
          [⟨⟨[], none⟩, .genericStructItem ⟨⟨26, 53⟩, ⟨26, 32⟩, identAt 33 34 "W", none,
            some ⟨⟨35, 50⟩, ⟨35, 40⟩,
              [⟨.type ⟨41, 49⟩ ⟨typeAt 41 43 "u8", [.leaf ⟨41, 43⟩ (.word "u8")]⟩
                  ⟨⟨43, 49⟩, ⟨43, 44⟩, [⟨.trait ⟨⟨45, 49⟩, none, none, traitAt 45 49 "Copy"⟩, none⟩]⟩,
                some ⟨49, 50⟩⟩]⟩, ⟨51, 52⟩, ⟨52, 53⟩, []⟩⟩,
           ⟨⟨[], none⟩, .structItem ⟨⟨54, 66⟩, ⟨54, 60⟩, identAt 61 65 "Tail", .unit ⟨65, 66⟩⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .structItem ⟨⟨69, 83⟩, ⟨69, 75⟩, identAt 76 80 "Last", .named ⟨81, 82⟩ ⟨82, 83⟩ []⟩⟩]⟩ :=
  by cbv

example : parseItemFile "struct W where {}" = .ok
    ⟨⟨0, 17⟩, [], [⟨⟨[], none⟩, .genericStructItem ⟨⟨0, 17⟩, ⟨0, 6⟩, identAt 7 8 "W", none,
      some ⟨⟨9, 14⟩, ⟨9, 14⟩, []⟩, ⟨15, 16⟩, ⟨16, 17⟩, []⟩⟩]⟩ := by cbv

example : (parseItemFile "struct Q<T> where Box<<T as Tr>::Assoc>: Tr { f: Box<<T as Tr>::Assoc> }").isOk =
    true := by cbv

example : (parseItemFile "mod m { #[a] pub struct S<'a, T, const N: usize> where T: 'a { f: &'a T } }").isOk =
    true := by cbv

private def issue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match parseItemFile source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | .ok _ => none

example : issue "struct S<T,,U> {}" =
    some (.parse, .expected, ⟨11, 12⟩, "expected identifier") := by cbv
example : issue "struct S<T> where T: Tr U: Tr {}" =
    some (.parse, .expected, ⟨24, 25⟩, "expected + or end of bounds") := by cbv
example : issue "struct S<T> where , {}" =
    some (.parse, .expected, ⟨18, 19⟩, "expected identifier") := by cbv
example : issue "struct S<T> where T: Tr" =
    some (.parse, .expected, ⟨23, 23⟩, "expected struct field braces") := by cbv
example : issue "mod m { struct S<T> where T: Tr }" =
    some (.parse, .expected, ⟨32, 32⟩, "expected struct field braces") := by cbv
example : ((parseItemFile "struct S<T> {").mapError fun d => (d.phase, d.code, d.span, d.relatedSpan)) =
    .error (.group, .unclosedGroup, ⟨13, 13⟩, some ⟨12, 13⟩) := by cbv
example : issue "struct S<T> { f: T g: T }" =
    some (.parse, .expected, ⟨19, 20⟩, "expected , or end of struct fields") := by cbv
example : issue "struct S<T>> {}" =
    some (.parse, .expected, ⟨11, 12⟩, "expected struct field braces") := by cbv
example : (parseItemFile "struct S<T> {};").isOk = false := by cbv

-- Rustc parses each of these forms. The new header is limited to named structs.
example : ["struct S<T>(T);", "struct S<T>;", "struct S where u8: Copy;", "union U<T> { f: T }",
    "enum E<T> { A(T) }", "fn f<T: Tr>() {}", "fn f<T>() where T: Tr {}", "impl<T> S<T> {}",
    "trait Tr<T> {}", "fn f() { struct S<T> { f: T } }", "struct S<T = u8> {}",
    "struct S<T> where for<'a> T: Tr {}"].all (fun source => !(parseItemFile source).isOk) = true := by cbv

example : (parseFile "fn f<T>() {}").isOk = true := by cbv
example : (parseItemFile "struct S<T> {} fn f<T>() {}").isOk = true := by cbv
example : (parseFile "struct S<T> {} fn f<T>() {}").isOk = false := by cbv

end Silmaril.Languages.Rust.Frontend
