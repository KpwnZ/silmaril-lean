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

/-! # Rust 2024 generic enums through the shared item frontend -/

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
  "#[a] pub(crate) enum r#gen<'a,T,const N: usize> where Box<Vec<T>>: Tr+'a, " ++
  "{ #[v] pub U, Tup(#[t] pub Box<Vec<T>>, &'a T,), Rec { #[f] pub β: Vec<T>, }, EmptyT(), EmptyR{} }"

private def decoratedParams : GenericParams :=
  ⟨⟨26, 47⟩, ⟨26, 27⟩,
    [⟨.lifetime ⟨27, 29⟩ ⟨⟨27, 29⟩, "a"⟩ none, some ⟨29, 30⟩⟩,
     ⟨.type ⟨30, 31⟩ (identAt 30 31 "T") none, some ⟨31, 32⟩⟩,
     ⟨.const ⟨32, 46⟩ ⟨32, 37⟩ (identAt 38 39 "N") ⟨39, 40⟩
        ⟨typeAt 41 46 "usize", [.leaf ⟨41, 46⟩ (.word "usize")]⟩, none⟩], ⟨46, 47⟩⟩

private def decoratedWhere : WhereClause :=
  ⟨⟨48, 73⟩, ⟨48, 53⟩,
    [⟨.type ⟨54, 72⟩
        ⟨.path ⟨54, 65⟩ (identAt 54 57 "Box")
            [.path ⟨58, 64⟩ (identAt 58 61 "Vec") [typeAt 62 63 "T"]],
          [.leaf ⟨54, 57⟩ (.word "Box"), .leaf ⟨57, 58⟩ (.punct '<' .alone),
           .leaf ⟨58, 61⟩ (.word "Vec"), .leaf ⟨61, 62⟩ (.punct '<' .alone),
           .leaf ⟨62, 63⟩ (.word "T"), .leaf ⟨63, 64⟩ (.punct '>' .joint),
           .leaf ⟨64, 65⟩ (.punct '>' .joint)]⟩
        ⟨⟨65, 72⟩, ⟨65, 66⟩,
          [⟨.trait ⟨⟨67, 69⟩, none, none, traitAt 67 69 "Tr"⟩, some ⟨69, 70⟩⟩,
           ⟨.lifetime ⟨⟨70, 72⟩, "a"⟩, none⟩]⟩, some ⟨72, 73⟩⟩]⟩

private def decoratedEnum : Decorated Item :=
  ⟨⟨[bareAttr 0 "a"], some (.restricted ⟨5, 8⟩ ⟨8, 9⟩ .crate ⟨9, 14⟩ ⟨14, 15⟩)⟩,
    .genericEnumItem ⟨⟨16, 173⟩, ⟨16, 20⟩, ⟨⟨21, 26⟩, "gen", true⟩,
      some decoratedParams, some decoratedWhere, ⟨74, 75⟩, ⟨172, 173⟩,
      [⟨⟨[bareAttr 76 "v"], some (.pub ⟨81, 84⟩)⟩,
        ⟨⟨85, 86⟩, identAt 85 86 "U", .unit, some ⟨86, 87⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨88, 121⟩, identAt 88 91 "Tup", .tuple ⟨91, 92⟩ ⟨120, 121⟩
          [⟨⟨[bareAttr 92 "t"], some (.pub ⟨97, 100⟩)⟩, ⟨⟨101, 112⟩,
            .path ⟨101, 112⟩ (identAt 101 104 "Box")
              [.path ⟨105, 111⟩ (identAt 105 108 "Vec") [typeAt 109 110 "T"]],
            some ⟨112, 113⟩⟩⟩,
           ⟨⟨[], none⟩, ⟨⟨114, 119⟩, .ref ⟨114, 119⟩ (some ⟨⟨115, 117⟩, "a"⟩)
              .immutable (typeAt 118 119 "T"), some ⟨119, 120⟩⟩⟩], some ⟨121, 122⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨123, 151⟩, identAt 123 126 "Rec", .named ⟨127, 128⟩ ⟨150, 151⟩
          [⟨⟨[bareAttr 129 "f"], some (.pub ⟨134, 137⟩)⟩,
            ⟨⟨138, 148⟩, identAt 138 140 "β", ⟨140, 141⟩,
              .path ⟨142, 148⟩ (identAt 142 145 "Vec") [typeAt 146 147 "T"],
              some ⟨148, 149⟩⟩⟩], some ⟨151, 152⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨153, 161⟩, identAt 153 159 "EmptyT", .tuple ⟨159, 160⟩ ⟨160, 161⟩ [],
          some ⟨161, 162⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨163, 171⟩, identAt 163 169 "EmptyR", .named ⟨169, 170⟩ ⟨170, 171⟩ [],
          none⟩⟩]⟩⟩

example : parseItemFile decoratedSource = .ok ⟨⟨0, 173⟩, [], [decoratedEnum]⟩ := by cbv

private def simpleGenericEnum : Decorated Item :=
  ⟨⟨[], none⟩, .genericEnumItem ⟨⟨0, 18⟩, ⟨0, 4⟩, identAt 5 6 "E",
    some ⟨⟨6, 9⟩, ⟨6, 7⟩, [⟨.type ⟨7, 8⟩ (identAt 7 8 "T") none, none⟩], ⟨8, 9⟩⟩,
    none, ⟨10, 11⟩, ⟨17, 18⟩,
    [⟨⟨[], none⟩, ⟨⟨12, 16⟩, identAt 12 13 "A", .tuple ⟨13, 14⟩ ⟨15, 16⟩
        [⟨⟨[], none⟩, ⟨⟨14, 15⟩, typeAt 14 15 "T", none⟩⟩], none⟩⟩]⟩⟩

example : parseItemFile "enum E<T> { A(T) }" = .ok ⟨⟨0, 18⟩, [], [simpleGenericEnum]⟩ := by cbv

example (suffix : List TokenTree) :
    Grammar.parseItemPrefix 40
      (.leaf ⟨0, 4⟩ (.word "enum") :: .leaf ⟨5, 6⟩ (.word "E") ::
        .leaf ⟨6, 7⟩ (.punct '<' .alone) :: .leaf ⟨7, 8⟩ (.word "T") ::
        .leaf ⟨8, 9⟩ (.punct '>' .alone) :: .group .brace ⟨10, 11⟩ ⟨17, 18⟩
          [.leaf ⟨12, 13⟩ (.word "A"),
           .group .paren ⟨13, 14⟩ ⟨15, 16⟩ [.leaf ⟨14, 15⟩ (.word "T")]] :: suffix) =
      .ok (simpleGenericEnum, suffix) := by cbv

example : parseItemFile "enum Empty<> {} mod m { enum W where u8: Copy, { A } enum Plain {} } enum Z where {}" =
    .ok ⟨⟨0, 84⟩, [],
      [⟨⟨[], none⟩, .genericEnumItem ⟨⟨0, 15⟩, ⟨0, 4⟩, identAt 5 10 "Empty",
        some ⟨⟨10, 12⟩, ⟨10, 11⟩, [], ⟨11, 12⟩⟩, none, ⟨13, 14⟩, ⟨14, 15⟩, []⟩⟩,
       ⟨⟨[], none⟩, .modItem ⟨⟨16, 68⟩, ⟨16, 19⟩, identAt 20 21 "m", .inline ⟨22, 23⟩ ⟨67, 68⟩ []
          [⟨⟨[], none⟩, .genericEnumItem ⟨⟨24, 52⟩, ⟨24, 28⟩, identAt 29 30 "W", none,
            some ⟨⟨31, 46⟩, ⟨31, 36⟩,
              [⟨.type ⟨37, 45⟩ ⟨typeAt 37 39 "u8", [.leaf ⟨37, 39⟩ (.word "u8")]⟩
                  ⟨⟨39, 45⟩, ⟨39, 40⟩, [⟨.trait ⟨⟨41, 45⟩, none, none, traitAt 41 45 "Copy"⟩, none⟩]⟩,
                some ⟨45, 46⟩⟩]⟩, ⟨47, 48⟩, ⟨51, 52⟩,
            [⟨⟨[], none⟩, ⟨⟨49, 50⟩, identAt 49 50 "A", .unit, none⟩⟩]⟩⟩,
           ⟨⟨[], none⟩, .enumItem ⟨⟨53, 66⟩, ⟨53, 57⟩, identAt 58 63 "Plain", ⟨64, 65⟩, ⟨65, 66⟩, []⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .genericEnumItem ⟨⟨69, 84⟩, ⟨69, 73⟩, identAt 74 75 "Z", none,
        some ⟨⟨76, 81⟩, ⟨76, 81⟩, []⟩, ⟨82, 83⟩, ⟨83, 84⟩, []⟩⟩]⟩ := by cbv

example : decoratedEnum.value.span = ⟨16, 173⟩ := rfl

private def issue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match parseItemFile source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | .ok _ => none

example : issue "enum E<T,,U> {}" =
    some (.parse, .expected, ⟨9, 10⟩, "expected identifier") := by cbv
example : issue "enum E<T> where T: Tr U: Tr {}" =
    some (.parse, .expected, ⟨22, 23⟩, "expected + or end of bounds") := by cbv
example : issue "enum E<T> where , {}" =
    some (.parse, .expected, ⟨16, 17⟩, "expected identifier") := by cbv
example : issue "enum E<T> where T: Tr" =
    some (.parse, .expected, ⟨21, 21⟩, "expected enum variant braces") := by cbv
example : issue "mod m { enum E<T> where T: Tr }" =
    some (.parse, .expected, ⟨30, 30⟩, "expected enum variant braces") := by cbv
example : issue "enum E<T>> {}" =
    some (.parse, .expected, ⟨9, 10⟩, "expected enum variant braces") := by cbv
example : issue "enum E<T> { A B }" =
    some (.parse, .expected, ⟨14, 15⟩, "expected , or end of enum variants") := by cbv
example : ((parseItemFile "enum E<T> {").mapError fun d => (d.phase, d.code, d.span, d.relatedSpan)) =
    .error (.group, .unclosedGroup, ⟨11, 11⟩, some ⟨10, 11⟩) := by cbv

example : issue "enum E<T> { A = 1 }" =
    some (.parse, .unsupported, ⟨14, 15⟩, "enum variant discriminants are outside this fragment") := by cbv
example : issue "enum E where { A() = 1 }" =
    some (.parse, .unsupported, ⟨19, 20⟩, "enum variant discriminants are outside this fragment") := by cbv
example : issue "enum E<T> where T: Tr { A {} = 1 }" =
    some (.parse, .unsupported, ⟨29, 30⟩, "enum variant discriminants are outside this fragment") := by cbv

end Silmaril.Languages.Rust.Frontend
