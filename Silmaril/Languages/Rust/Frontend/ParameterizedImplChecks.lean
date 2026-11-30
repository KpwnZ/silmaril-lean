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

/-! # Clause-free Rust impls with written path arguments -/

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

private def plainPath (start stop : Nat) (name : String) : GenericSpelling (SourcePath Ty) :=
  ⟨⟨⟨start, stop⟩, none, ⟨.ident (identAt start stop name), none⟩, []⟩, [wordAt start stop name]⟩

private def u8Path (start nameEnd : Nat) (name : String) : GenericSpelling (SourcePath Ty) :=
  let argStart := nameEnd + 1
  let argEnd := nameEnd + 3
  ⟨⟨⟨start, argEnd + 1⟩, none, ⟨.ident (identAt start nameEnd name),
      some ⟨none, ⟨nameEnd, argStart⟩, [typeAt argStart argEnd "u8"], [], ⟨argEnd, argEnd + 1⟩⟩⟩, []⟩,
    [wordAt start nameEnd name, punctAt nameEnd '<', wordAt argStart argEnd "u8", punctAt argEnd '>']⟩

private def bareAttr (start : Nat) (name : String) (inner : Bool := false) : Attribute :=
  let bracket := start + if inner then 2 else 1
  let nameSpan : Span := ⟨bracket + 1, bracket + 2⟩
  ⟨⟨start, bracket + 3⟩, ⟨start, start + 1⟩,
    if inner then .inner ⟨start + 1, bracket⟩ else .outer,
    ⟨bracket, bracket + 1⟩, ⟨bracket + 2, bracket + 3⟩, none,
    ⟨nameSpan, none, ⟨nameSpan, name⟩, []⟩, .bare⟩

private def traitPath : GenericSpelling (SourcePath Ty) :=
  ⟨⟨⟨28, 54⟩, some ⟨28, 30⟩, ⟨.ident (identAt 30 33 "api"), none⟩,
      [⟨⟨33, 35⟩, ⟨.ident ⟨⟨35, 41⟩, "type", true⟩,
        some ⟨some ⟨41, 43⟩, ⟨43, 44⟩,
          [.path ⟨44, 52⟩ (identAt 44 47 "Box") [typeAt 48 50 "β"]], [⟨52, 53⟩], ⟨53, 54⟩⟩⟩⟩]⟩,
    [punctAt 28 ':' .joint, punctAt 29 ':', wordAt 30 33 "api", punctAt 33 ':' .joint, punctAt 34 ':',
      wordAt 35 41 "r#type", punctAt 41 ':' .joint, punctAt 42 ':' .joint, punctAt 43 '<',
      wordAt 44 47 "Box", punctAt 47 '<', wordAt 48 50 "β", punctAt 50 ',' .joint,
      punctAt 51 '>' .joint, punctAt 52 ',' .joint, punctAt 53 '>']⟩

private def selfPath : GenericSpelling (SourcePath Ty) :=
  ⟨⟨⟨59, 81⟩, none, ⟨.keyword ⟨59, 64⟩ .crate, none⟩,
      [⟨⟨64, 66⟩, ⟨.ident (identAt 66 70 "Node"), some ⟨none, ⟨79, 80⟩, [], [], ⟨80, 81⟩⟩⟩⟩]⟩,
    [wordAt 59 64 "crate", punctAt 64 ':' .joint, punctAt 65 ':', wordAt 66 70 "Node",
      punctAt 79 '<' .joint, punctAt 80 '>']⟩

private def decoratedImpl : Decorated Item :=
  ⟨⟨[bareAttr 7 "o"], some (.restricted ⟨12, 15⟩ ⟨15, 16⟩ .crate ⟨16, 21⟩ ⟨21, 22⟩)⟩,
    .parameterizedImplItem ⟨⟨23, 110⟩, ⟨23, 27⟩, some ⟨traitPath, ⟨55, 58⟩⟩, selfPath,
      ⟨⟨82, 83⟩, ⟨109, 110⟩, [bareAttr 84 "i" true],
        [⟨⟨[bareAttr 90 "a"], some (.pub ⟨95, 98⟩)⟩, ⟨⟨99, 108⟩,
          ⟨⟨99, 101⟩, identAt 102 103 "f", ⟨103, 104⟩, ⟨104, 105⟩, [], none⟩,
          .definition ⟨106, 107⟩ ⟨107, 108⟩ ⟨⟨106, 108⟩, [], none⟩⟩⟩]⟩⟩⟩

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseItemPrefix stream.eofByte stream.trees

example : itemPrefix ("/*é*/ #[o] pub(crate) impl ::api::r#type::<Box<β,>,> for crate::Node /*gap*/ <> " ++
      "{ #![i] #[a] pub fn f() {} } struct Tail;") =
    .ok (decoratedImpl, [wordAt 111 117 "struct", wordAt 118 122 "Tail", punctAt 122 ';']) := by cbv

example : decoratedImpl.value.span = ⟨23, 110⟩ := rfl

example : (match decoratedImpl.value with
    | .parameterizedImplItem item => some item.headerSpan
    | _ => none) = some ⟨23, 81⟩ := rfl

example (suffix : List TokenTree) : Grammar.parseItemPrefix 30
    (wordAt 0 4 "impl" :: wordAt 5 6 "S" :: punctAt 6 '<' .joint :: punctAt 7 '>' ::
      .group .brace ⟨9, 10⟩ ⟨10, 11⟩ [] :: punctAt 11 ';' :: suffix) =
    .ok (⟨⟨[], none⟩, .parameterizedImplItem ⟨⟨0, 11⟩, ⟨0, 4⟩, none,
      ⟨⟨⟨5, 8⟩, none, ⟨.ident (identAt 5 6 "S"), some ⟨none, ⟨6, 7⟩, [], [], ⟨7, 8⟩⟩⟩, []⟩,
        [wordAt 5 6 "S", punctAt 6 '<' .joint, punctAt 7 '>']⟩,
      ⟨⟨9, 10⟩, ⟨10, 11⟩, [], []⟩⟩⟩, punctAt 11 ';' :: suffix) := by cbv

example : parseItemFile ("impl S<u8> {} mod m { impl Tr<u8> for S {} impl Tr for S<u8> {} " ++
      "impl Tr<u8> for S<u8> {} impl Tr for S {} } ") =
    .ok ⟨⟨0, 108⟩, [],
      [⟨⟨[], none⟩, .parameterizedImplItem ⟨⟨0, 13⟩, ⟨0, 4⟩, none, u8Path 5 6 "S",
        ⟨⟨11, 12⟩, ⟨12, 13⟩, [], []⟩⟩⟩,
       ⟨⟨[], none⟩, .modItem ⟨⟨14, 107⟩, ⟨14, 17⟩, identAt 18 19 "m", .inline ⟨20, 21⟩ ⟨106, 107⟩ []
          [⟨⟨[], none⟩, .parameterizedImplItem ⟨⟨22, 42⟩, ⟨22, 26⟩, some ⟨u8Path 27 29 "Tr", ⟨34, 37⟩⟩,
            plainPath 38 39 "S", ⟨⟨40, 41⟩, ⟨41, 42⟩, [], []⟩⟩⟩,
           ⟨⟨[], none⟩, .parameterizedImplItem ⟨⟨43, 63⟩, ⟨43, 47⟩, some ⟨plainPath 48 50 "Tr", ⟨51, 54⟩⟩,
            u8Path 55 56 "S", ⟨⟨61, 62⟩, ⟨62, 63⟩, [], []⟩⟩⟩,
           ⟨⟨[], none⟩, .parameterizedImplItem ⟨⟨64, 88⟩, ⟨64, 68⟩, some ⟨u8Path 69 71 "Tr", ⟨76, 79⟩⟩,
            u8Path 80 81 "S", ⟨⟨86, 87⟩, ⟨87, 88⟩, [], []⟩⟩⟩,
           ⟨⟨[], none⟩, .implItem ⟨⟨89, 105⟩, ⟨89, 93⟩, some ⟨typeAt 94 96 "Tr", ⟨97, 100⟩⟩,
            typeAt 101 102 "S", ⟨⟨103, 104⟩, ⟨104, 105⟩, [], []⟩⟩⟩]⟩⟩]⟩ := by cbv

#guard match parseItemFile ("impl S {} impl<T> S<T> {} impl<T> Tr<T> for S<T> {} " ++
    "impl S<u8> where {} impl Tr<u8> for S<u8> where {}") with
  | .ok ⟨_, _, [⟨_, .implItem ⟨_, _, none, .path .., _⟩⟩,
      ⟨_, .genericImplItem ⟨_, _, some _, _, none, _⟩⟩,
      ⟨_, .genericTraitImplItem ⟨_, _, some _, _, _, _, none, _⟩⟩,
      ⟨_, .genericImplItem ⟨_, _, none, _, some _, _⟩⟩,
      ⟨_, .genericTraitImplItem ⟨_, _, none, _, _, _, some _, _⟩⟩]⟩ => true
  | _ => false

#guard (parseItemFile ("impl a::S<T> {} impl Tr<> for S {} impl Tr for a<A>::S {} " ++
  "impl Tr<T> for S {} impl Tr for S<T> {} impl a::b::S<u8> {} " ++
  "impl ::pkg::S<u8> {} impl crate::Tr<> for ::pkg::S {} impl S<Box<<T as Has>::A>> {}")).isOk

private def issue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match parseItemFile source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | .ok _ => none

example : issue "impl &S<u8> {}" =
    some (.parse, .unsupported, ⟨5, 11⟩, "expected an identifier path without type arguments") := by cbv
example : issue "impl Tr<u8> for &S {}" =
    some (.parse, .unsupported, ⟨16, 18⟩, "expected an unqualified type path for impl self type") := by cbv
example : issue "impl &Tr for S<u8> {}" =
    some (.parse, .unsupported, ⟨5, 8⟩, "expected an unqualified type path for impl trait reference") := by cbv
example : issue "impl Tr<u8> for <S as Has>::A {}" =
    some (.parse, .unsupported, ⟨16, 29⟩, "qualified self types are outside this impl fragment") := by cbv
example : issue "impl <T>::A<u8> {}" =
    some (.parse, .unsupported, ⟨5, 15⟩, "qualified self types are outside this impl fragment") := by cbv
example : issue "impl Tr for ::pkg::S {}" =
    some (.parse, .unsupported, ⟨12, 20⟩, "expected an identifier path without type arguments") := by cbv
example : issue "impl S<u8,,u16> {}" =
    some (.parse, .expected, ⟨10, 11⟩, "expected identifier") := by cbv
example : issue "impl Tr<u8> for {}" =
    some (.parse, .expected, ⟨16, 18⟩, "expected identifier") := by cbv
example : issue "mod m { impl Tr for S<u8> }" =
    some (.parse, .expected, ⟨26, 26⟩, "expected associated item braces") := by cbv
example : issue "impl S<u8>> {}" =
    some (.parse, .expected, ⟨10, 11⟩, "expected associated item braces") := by cbv
example : issue "impl S<u8> { fn f(); }" =
    some (.parse, .expected, ⟨19, 20⟩, "expected brace group") := by cbv
example : (parseItemFile "impl S<u8> {").mapError (fun d => (d.phase, d.code, d.span, d.relatedSpan)) =
    .error (.group, .unclosedGroup, ⟨12, 12⟩, some ⟨11, 12⟩) := by cbv

#guard (["impl ::S {}", "impl crate::S {}", "impl ::pkg::Tr for S {}", "impl Tr for crate::S {}",
  "impl (S<u8>,) {}", "impl Tr<u8> for () {}", "impl S<'static> {}", "impl S<1> {}",
  "impl S<{1}> {}", "impl Tr<Item = u8> for S {}", "impl Fn(u8) for S<u8> {}",
  "unsafe impl Tr<u8> for S {}", "impl !Tr<u8> for S {}", "impl<T> ::pkg::S<T> {}",
  "impl S<u8> { fn f<T>() {} }", "impl S<u8> { fn f(&self) {} }", "impl Tr<u8> for S { type A = u8; }",
  "impl S<u8>;", "impl S<u8> {};"].all fun source =>
    (issue source).any fun (phase, _, _, _) => phase == .parse)

#guard (parseFile "fn id<T>(x: T) -> T { x }").isOk
#guard (parseFile "impl S<u8> {} fn id<T>(x: T) -> T { x }").isOk == false

end Silmaril.Languages.Rust.Frontend
