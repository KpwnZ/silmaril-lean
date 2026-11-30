module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Generics
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Source.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid
meta import Silmaril.Languages.Rust.Frontend.Defs
meta import Silmaril.Languages.Rust.Frontend.Items

/-! # Positive impls with angle parameters or a where clause in the shared Rust item frontend -/

namespace Silmaril.Languages.Rust.Frontend

set_option maxRecDepth 4096

private def identAt (start stop : Nat) (name : String) : Ident :=
  ⟨⟨start, stop⟩, name, false⟩

private def typeAt (start stop : Nat) (name : String) : Ty :=
  .path ⟨start, stop⟩ (identAt start stop name) []

private def wordAt (start stop : Nat) (name : String) : TokenTree :=
  .leaf ⟨start, stop⟩ (.word name)

private def punctAt (start : Nat) (char : Char) (spacing : Spacing := .alone) : TokenTree :=
  .leaf ⟨start, start + 1⟩ (.punct char spacing)

private def plainPath (start stop : Nat) (name : String) : GenericSpelling Ty :=
  ⟨typeAt start stop name, [wordAt start stop name]⟩

private def bareAttr (start : Nat) (name : String) (inner : Bool := false) : Attribute :=
  let bracket := start + if inner then 2 else 1
  let nameSpan : Span := ⟨bracket + 1, bracket + 2⟩
  ⟨⟨start, bracket + 3⟩, ⟨start, start + 1⟩,
    if inner then .inner ⟨start + 1, bracket⟩ else .outer,
    ⟨bracket, bracket + 1⟩, ⟨bracket + 2, bracket + 3⟩, none,
    ⟨nameSpan, none, ⟨nameSpan, name⟩, []⟩, .bare⟩

private def copyPredicate (start colon bound : Nat) (name : String) : GenericListEntry WherePredicate :=
  let copySpan : Span := ⟨bound, bound + 4⟩
  let path : SourcePath Ty := ⟨copySpan, none, ⟨.ident (identAt bound (bound + 4) "Copy"), none⟩, []⟩
  ⟨.type ⟨start, bound + 4⟩ (plainPath start colon name)
    ⟨⟨colon, bound + 4⟩, ⟨colon, colon + 1⟩,
      [⟨.trait ⟨copySpan, none, none, ⟨path, [.leaf copySpan (.word "Copy")]⟩⟩, none⟩]⟩,
    some ⟨bound + 4, bound + 5⟩⟩

private def traitPath : GenericSpelling Ty :=
  ⟨.multiPath ⟨33, 54⟩ ⟨⟨identAt 33 36 "api", none⟩,
      ⟨⟨36, 38⟩, ⟨⟨⟨38, 44⟩, "type", true⟩,
        some ⟨none, ⟨44, 45⟩, [.path ⟨45, 53⟩ (identAt 45 48 "Box") [typeAt 49 51 "β"]], [],
          ⟨53, 54⟩⟩⟩⟩, []⟩,
    [wordAt 33 36 "api", punctAt 36 ':' .joint, punctAt 37 ':', wordAt 38 44 "r#type", punctAt 44 '<',
      wordAt 45 48 "Box", punctAt 48 '<', wordAt 49 51 "β", punctAt 51 ',' .joint,
      punctAt 52 '>' .joint, punctAt 53 '>']⟩

private def selfPath : GenericSpelling Ty :=
  ⟨.sourcePath ⟨⟨59, 72⟩, none, ⟨.keyword ⟨59, 64⟩ .crate, none⟩,
      [⟨⟨64, 66⟩, ⟨.ident (identAt 66 70 "Node"), some ⟨none, ⟨70, 71⟩, [], [], ⟨71, 72⟩⟩⟩⟩]⟩,
    [wordAt 59 64 "crate", punctAt 64 ':' .joint, punctAt 65 ':', wordAt 66 70 "Node",
      punctAt 70 '<' .joint, punctAt 71 '>']⟩

private def decoratedImpl : Decorated Item :=
  ⟨⟨[bareAttr 7 "o"], some (.restricted ⟨12, 15⟩ ⟨15, 16⟩ .crate ⟨16, 21⟩ ⟨21, 22⟩)⟩,
    .genericTraitImplItem ⟨⟨23, 117⟩, ⟨23, 27⟩,
      some ⟨⟨27, 32⟩, ⟨27, 28⟩, [⟨.type ⟨28, 30⟩ (identAt 28 30 "β") none, some ⟨30, 31⟩⟩], ⟨31, 32⟩⟩,
      traitPath, ⟨55, 58⟩, selfPath, some ⟨⟨73, 88⟩, ⟨73, 78⟩, [copyPredicate 79 81 83 "β"]⟩,
      ⟨⟨89, 90⟩, ⟨116, 117⟩, [bareAttr 91 "i" true],
        [⟨⟨[bareAttr 97 "a"], some (.pub ⟨102, 105⟩)⟩, ⟨⟨106, 115⟩,
          ⟨⟨106, 108⟩, identAt 109 110 "f", ⟨110, 111⟩, ⟨111, 112⟩, [], none⟩,
          .definition ⟨113, 114⟩ ⟨114, 115⟩ ⟨⟨113, 115⟩, [], none⟩⟩⟩]⟩⟩⟩

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseItemPrefix stream.eofByte stream.trees

example : itemPrefix ("/*é*/ #[o] pub(crate) impl<β,> api::r#type<Box<β,>> for crate::Node<> " ++
      "where β: Copy, { #![i] #[a] pub fn f() {} } struct Tail;") =
    .ok (decoratedImpl, [wordAt 118 124 "struct", wordAt 125 129 "Tail", punctAt 129 ';']) := by cbv

example : decoratedImpl.value.span = ⟨23, 117⟩ := rfl

example : (match decoratedImpl.value with
    | .genericTraitImplItem item => some item.headerSpan
    | _ => none) = some ⟨23, 88⟩ := rfl

example (suffix : List TokenTree) : Grammar.parseItemPrefix 40
    (wordAt 0 4 "impl" :: punctAt 4 '<' :: wordAt 5 6 "T" :: punctAt 6 '>' ::
      wordAt 8 10 "Tr" :: wordAt 11 14 "for" :: wordAt 15 16 "S" ::
      .group .brace ⟨17, 18⟩ ⟨18, 19⟩ [] :: punctAt 19 ';' :: suffix) =
    .ok (⟨⟨[], none⟩, .genericTraitImplItem ⟨⟨0, 19⟩, ⟨0, 4⟩,
      some ⟨⟨4, 7⟩, ⟨4, 5⟩, [⟨.type ⟨5, 6⟩ (identAt 5 6 "T") none, none⟩], ⟨6, 7⟩⟩,
      plainPath 8 10 "Tr", ⟨11, 14⟩, plainPath 15 16 "S", none,
      ⟨⟨17, 18⟩, ⟨18, 19⟩, [], []⟩⟩⟩, punctAt 19 ';' :: suffix) := by cbv

example : parseItemFile ("impl<> Tr<T> for S<T> {} mod m { impl Tr for W where u8: Copy, {} " ++
      "impl Tr for W {} impl W where {} } impl Tr for W where {} ") =
    .ok ⟨⟨0, 124⟩, [],
      [⟨⟨[], none⟩, .genericTraitImplItem ⟨⟨0, 24⟩, ⟨0, 4⟩, some ⟨⟨4, 6⟩, ⟨4, 5⟩, [], ⟨5, 6⟩⟩,
        ⟨.path ⟨7, 12⟩ (identAt 7 9 "Tr") [typeAt 10 11 "T"],
          [wordAt 7 9 "Tr", punctAt 9 '<', wordAt 10 11 "T", punctAt 11 '>']⟩, ⟨13, 16⟩,
        ⟨.path ⟨17, 21⟩ (identAt 17 18 "S") [typeAt 19 20 "T"],
          [wordAt 17 18 "S", punctAt 18 '<', wordAt 19 20 "T", punctAt 20 '>']⟩,
        none, ⟨⟨22, 23⟩, ⟨23, 24⟩, [], []⟩⟩⟩,
       ⟨⟨[], none⟩, .modItem ⟨⟨25, 100⟩, ⟨25, 28⟩, identAt 29 30 "m", .inline ⟨31, 32⟩ ⟨99, 100⟩ []
          [⟨⟨[], none⟩, .genericTraitImplItem ⟨⟨33, 65⟩, ⟨33, 37⟩, none,
            plainPath 38 40 "Tr", ⟨41, 44⟩, plainPath 45 46 "W",
            some ⟨⟨47, 62⟩, ⟨47, 52⟩, [copyPredicate 53 55 57 "u8"]⟩, ⟨⟨63, 64⟩, ⟨64, 65⟩, [], []⟩⟩⟩,
           ⟨⟨[], none⟩, .implItem ⟨⟨66, 82⟩, ⟨66, 70⟩, some ⟨typeAt 71 73 "Tr", ⟨74, 77⟩⟩,
            typeAt 78 79 "W", ⟨⟨80, 81⟩, ⟨81, 82⟩, [], []⟩⟩⟩,
           ⟨⟨[], none⟩, .genericImplItem ⟨⟨83, 98⟩, ⟨83, 87⟩, none, plainPath 88 89 "W",
            some ⟨⟨90, 95⟩, ⟨90, 95⟩, []⟩, ⟨⟨96, 97⟩, ⟨97, 98⟩, [], []⟩⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .genericTraitImplItem ⟨⟨101, 123⟩, ⟨101, 105⟩, none,
        plainPath 106 108 "Tr", ⟨109, 112⟩, plainPath 113 114 "W",
        some ⟨⟨115, 120⟩, ⟨115, 120⟩, []⟩, ⟨⟨121, 122⟩, ⟨122, 123⟩, [], []⟩⟩⟩]⟩ := by cbv

#guard (parseItemFile ("impl<T> Tr for S<T> {} impl Tr for S where S: Copy {} " ++
  "impl<T,> ::pkg::Tr::<T,> for ::pkg::S<T> {} impl ::pkg::Tr for crate::S where {} " ++
  "impl<T> crate::Tr<Box<<T as Has>::A>> for pkg::S<T> where T: Copy {} " ++
  "impl Tr<u8> for S<u8> where u8: Copy {}")).isOk

private def issue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match parseItemFile source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | .ok _ => none

example : issue "impl<T> &Tr for S {}" =
    some (.parse, .unsupported, ⟨8, 11⟩, "expected an unqualified type path for impl trait reference") := by cbv
example : issue "impl<T> Tr for &S {}" =
    some (.parse, .unsupported, ⟨15, 17⟩, "expected an unqualified type path for impl self type") := by cbv
example : issue "impl<T> <T as Has>::A for S {}" =
    some (.parse, .unsupported, ⟨8, 21⟩, "expected an unqualified type path for impl trait reference") := by cbv
example : issue "impl<T> Tr for <T as Has>::A {}" =
    some (.parse, .unsupported, ⟨15, 28⟩, "qualified self types are outside this impl fragment") := by cbv
example : issue "impl<T> ::pkg::Tr<T> for S {}" =
    some (.parse, .unsupported, ⟨4, 20⟩, "expected an unqualified type path for impl trait reference") := by cbv
example : issue "impl<T,,U> Tr for S {}" =
    some (.parse, .expected, ⟨7, 8⟩, "expected identifier") := by cbv
example : issue "impl<T> Tr for {}" =
    some (.parse, .expected, ⟨15, 17⟩, "expected identifier") := by cbv
example : issue "impl Tr for S where , {}" =
    some (.parse, .expected, ⟨20, 21⟩, "expected identifier") := by cbv
example : issue "impl<T> Tr for S where T: Copy;" =
    some (.parse, .expected, ⟨30, 31⟩, "expected associated item braces") := by cbv
example : issue "mod m { impl Tr for S where S: Copy }" =
    some (.parse, .expected, ⟨36, 36⟩, "expected associated item braces") := by cbv
example : issue "impl<T> Tr for S { fn f(); }" =
    some (.parse, .expected, ⟨25, 26⟩, "expected brace group") := by cbv
example : (parseItemFile "impl<T> Tr for S {").mapError (fun d => (d.phase, d.code, d.span, d.relatedSpan)) =
    .error (.group, .unclosedGroup, ⟨18, 18⟩, some ⟨17, 18⟩) := by cbv

#guard (["impl Tr<T> for S {}", "impl Tr for S<> {}", "impl ::pkg::Tr for S {}", "impl Tr for crate::S {}",
  "impl<T> Tr for () {}", "impl<T> Tr for (S,) {}", "impl<T> Tr for [S; 1] {}", "impl<T> Tr for *const S {}",
  "unsafe impl<T> Tr for S<T> {}", "impl<T> !Tr for S<T> {}", "impl<'a> Tr<'a> for S {}",
  "impl<T> Tr<Item = u8> for S {}", "impl<T> Tr for S<1> {}", "impl<T = u8> Tr for S {}",
  "impl<T> Tr for S where for<'a> T: Bound<'a> {}", "impl<T> Tr for S { fn f<U>() {} }",
  "impl<T> Tr for S { fn f(&self) {} }", "impl<T> Tr for S { type A = u8; }",
  "impl<T> Tr for S where T: Copy U: Copy {}", "impl<T> Tr for S<T>> {}", "impl<T> Tr S {}",
  "impl<T> Tr for S", "impl<T> Tr for S {};"].all fun source =>
    (issue source).any fun (phase, _, _, _) => phase == .parse)

#guard (parseFile "fn id<T>(x: T) -> T { x }").isOk
#guard (parseFile "impl<T> Tr for S<T> {} fn id<T>(x: T) -> T { x }").isOk == false

end Silmaril.Languages.Rust.Frontend
