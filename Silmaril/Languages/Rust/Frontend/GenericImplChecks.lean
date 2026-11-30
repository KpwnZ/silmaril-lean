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

/-! # Rust 2024 clause-bearing inherent impls in the shared item frontend -/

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
  ⟨.type ⟨start, bound + 4⟩ ⟨typeAt start colon name, [wordAt start colon name]⟩
    ⟨⟨colon, bound + 4⟩, ⟨colon, colon + 1⟩,
      [⟨.trait ⟨copySpan, none, none, ⟨path, [.leaf copySpan (.word "Copy")]⟩⟩, none⟩]⟩,
    some ⟨bound + 4, bound + 5⟩⟩

private def selfPath : GenericSpelling Ty :=
  ⟨.sourcePath ⟨⟨33, 64⟩, none, ⟨.keyword ⟨33, 38⟩ .crate, none⟩,
    [⟨⟨38, 40⟩, ⟨.ident ⟨⟨40, 46⟩, "type", true⟩,
      some ⟨none, ⟨46, 47⟩, [.path ⟨47, 55⟩ (identAt 47 50 "Box") [typeAt 51 53 "β"]], [], ⟨55, 56⟩⟩⟩⟩,
     ⟨⟨56, 58⟩, ⟨.ident (identAt 58 62 "Node"), some ⟨none, ⟨62, 63⟩, [], [], ⟨63, 64⟩⟩⟩⟩]⟩,
    [wordAt 33 38 "crate", punctAt 38 ':' .joint, punctAt 39 ':', wordAt 40 46 "r#type",
      punctAt 46 '<', wordAt 47 50 "Box", punctAt 50 '<', wordAt 51 53 "β", punctAt 53 ',' .joint,
      punctAt 54 '>' .joint, punctAt 55 '>' .joint, punctAt 56 ':' .joint, punctAt 57 ':',
      wordAt 58 62 "Node", punctAt 62 '<' .joint, punctAt 63 '>']⟩

private def decoratedImpl : Decorated Item :=
  ⟨⟨[bareAttr 7 "o"], some (.restricted ⟨12, 15⟩ ⟨15, 16⟩ .crate ⟨16, 21⟩ ⟨21, 22⟩)⟩,
    .genericImplItem ⟨⟨23, 109⟩, ⟨23, 27⟩,
      some ⟨⟨27, 32⟩, ⟨27, 28⟩, [⟨.type ⟨28, 30⟩ (identAt 28 30 "β") none, some ⟨30, 31⟩⟩], ⟨31, 32⟩⟩,
      selfPath, some ⟨⟨65, 80⟩, ⟨65, 70⟩, [copyPredicate 71 73 75 "β"]⟩,
      ⟨⟨81, 82⟩, ⟨108, 109⟩, [bareAttr 83 "i" true],
        [⟨⟨[bareAttr 89 "a"], some (.pub ⟨94, 97⟩)⟩, ⟨⟨98, 107⟩,
          ⟨⟨98, 100⟩, identAt 101 102 "f", ⟨102, 103⟩, ⟨103, 104⟩, [], none⟩,
          .definition ⟨105, 106⟩ ⟨106, 107⟩ ⟨⟨105, 107⟩, [], none⟩⟩⟩]⟩⟩⟩

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseItemPrefix stream.eofByte stream.trees

example : itemPrefix ("/*é*/ #[o] pub(crate) impl<β,> crate::r#type<Box<β,>>::Node<> where β: Copy, " ++
      "{ #![i] #[a] pub fn f() {} } struct Tail;") =
    .ok (decoratedImpl, [wordAt 110 116 "struct", wordAt 117 121 "Tail", punctAt 121 ';']) := by cbv

example : decoratedImpl.value.span = ⟨23, 109⟩ := rfl

example : (match decoratedImpl.value with
    | .genericImplItem item => some item.headerSpan
    | _ => none) = some ⟨23, 80⟩ := rfl

example (suffix : List TokenTree) : Grammar.parseItemPrefix 30
    (wordAt 0 4 "impl" :: punctAt 4 '<' :: wordAt 5 6 "T" :: punctAt 6 '>' ::
      wordAt 8 9 "S" :: .group .brace ⟨10, 11⟩ ⟨11, 12⟩ [] :: punctAt 12 ';' :: suffix) =
    .ok (⟨⟨[], none⟩, .genericImplItem ⟨⟨0, 12⟩, ⟨0, 4⟩,
      some ⟨⟨4, 7⟩, ⟨4, 5⟩, [⟨.type ⟨5, 6⟩ (identAt 5 6 "T") none, none⟩], ⟨6, 7⟩⟩,
      ⟨typeAt 8 9 "S", [wordAt 8 9 "S"]⟩, none, ⟨⟨10, 11⟩, ⟨11, 12⟩, [], []⟩⟩⟩,
      punctAt 12 ';' :: suffix) := by cbv

example : parseItemFile "impl<> S<T> {} mod m { impl W where u8: Copy, {} impl W {} } impl Last where {} " =
    .ok ⟨⟨0, 80⟩, [],
      [⟨⟨[], none⟩, .genericImplItem ⟨⟨0, 14⟩, ⟨0, 4⟩, some ⟨⟨4, 6⟩, ⟨4, 5⟩, [], ⟨5, 6⟩⟩,
        ⟨.path ⟨7, 11⟩ (identAt 7 8 "S") [typeAt 9 10 "T"],
          [wordAt 7 8 "S", punctAt 8 '<', wordAt 9 10 "T", punctAt 10 '>']⟩,
        none, ⟨⟨12, 13⟩, ⟨13, 14⟩, [], []⟩⟩⟩,
       ⟨⟨[], none⟩, .modItem ⟨⟨15, 60⟩, ⟨15, 18⟩, identAt 19 20 "m", .inline ⟨21, 22⟩ ⟨59, 60⟩ []
          [⟨⟨[], none⟩, .genericImplItem ⟨⟨23, 48⟩, ⟨23, 27⟩, none,
            ⟨typeAt 28 29 "W", [wordAt 28 29 "W"]⟩,
            some ⟨⟨30, 45⟩, ⟨30, 35⟩, [copyPredicate 36 38 40 "u8"]⟩, ⟨⟨46, 47⟩, ⟨47, 48⟩, [], []⟩⟩⟩,
           ⟨⟨[], none⟩, .implItem ⟨⟨49, 58⟩, ⟨49, 53⟩, none, typeAt 54 55 "W", ⟨⟨56, 57⟩, ⟨57, 58⟩, [], []⟩⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .genericImplItem ⟨⟨61, 79⟩, ⟨61, 65⟩, none,
        ⟨typeAt 66 70 "Last", [wordAt 66 70 "Last"]⟩, some ⟨⟨71, 76⟩, ⟨71, 76⟩, []⟩,
        ⟨⟨77, 78⟩, ⟨78, 79⟩, [], []⟩⟩⟩]⟩ := by cbv

#guard match parseItemFile ("mod m { impl<'a, T, const N: usize> ::pkg::S::<T, N,> where T: 'a { " ++
    "fn f(x: &'a T) {} } impl api::Tr for pkg::S { fn run() {} } }") with
  | .ok ⟨_, _, [⟨_, .modItem ⟨_, _, _, .inline _ _ []
      [⟨_, .genericImplItem ⟨_, _, some ⟨_, _, [⟨.lifetime .., _⟩, ⟨.type .., _⟩, ⟨.const .., _⟩], _⟩,
        ⟨.sourcePath ⟨_, some _, _, [⟨_, ⟨_, some ⟨some _, _, [_, _], [_, _], _⟩⟩⟩]⟩, _⟩,
        some ⟨_, _, [⟨.type _ _ ⟨_, _, [⟨.lifetime _, _⟩]⟩, _⟩]⟩,
        ⟨_, _, [], [⟨_, ⟨_, _, .definition ..⟩⟩]⟩⟩⟩,
       ⟨_, .implItem ⟨_, _, some ⟨.multiPath .., _⟩, .multiPath .., _⟩⟩]⟩⟩]⟩ => true
  | _ => false

#guard (parseItemFile ("impl<T> S<T> {} impl<T,> ::pkg::S<T> {} impl pkg::S<T> where T: Copy {} " ++
  "impl ::pkg::W where {} impl<T> S<Box<<T as Tr>::Assoc>> {}")).isOk

private def issue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match parseItemFile source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | .ok _ => none

example : issue "impl<T> Tr for S<T> {}" =
    some (.parse, .unsupported, ⟨4, 7⟩, "generic parameters on trait impls are outside this fragment") := by cbv
example : issue "impl Tr for S where S: Copy {}" =
    some (.parse, .unsupported, ⟨14, 19⟩, "where clauses on trait impls are outside this fragment") := by cbv
example : issue "impl Tr<T> for S {}" =
    some (.parse, .unsupported, ⟨5, 10⟩, "expected an identifier path without type arguments") := by cbv
example : issue "impl Tr for S<T> {}" =
    some (.parse, .unsupported, ⟨12, 16⟩, "expected an identifier path without type arguments") := by cbv
example : issue "impl <T as Tr>::A where {}" =
    some (.parse, .unsupported, ⟨5, 17⟩, "qualified self types are outside this impl fragment") := by cbv
example : issue "impl<T> <T>::A {}" =
    some (.parse, .unsupported, ⟨8, 14⟩, "qualified self types are outside this impl fragment") := by cbv
example : issue "impl<T> ::pkg::S<T> {}" =
    some (.parse, .unsupported, ⟨4, 19⟩, "qualified self types are outside this impl fragment") := by cbv
example : issue "impl<T,,U> S {}" =
    some (.parse, .expected, ⟨7, 8⟩, "expected identifier") := by cbv
example : issue "impl<T> S where , {}" =
    some (.parse, .expected, ⟨16, 17⟩, "expected identifier") := by cbv
example : issue "impl<T> S<T> where T: Copy;" =
    some (.parse, .expected, ⟨26, 27⟩, "expected associated item braces") := by cbv
example : issue "mod m { impl W where W: Copy }" =
    some (.parse, .expected, ⟨29, 29⟩, "expected associated item braces") := by cbv
example : issue "impl<T> S<T> { fn f(); }" =
    some (.parse, .expected, ⟨21, 22⟩, "expected brace group") := by cbv
example : (parseItemFile "impl<T> S<T> {").mapError (fun d => (d.phase, d.code, d.span, d.relatedSpan)) =
    .error (.group, .unclosedGroup, ⟨14, 14⟩, some ⟨13, 14⟩) := by cbv

private def rejectsSelfTy (before ty after : String) : Bool :=
  match issue (before ++ ty ++ after) with
  | some (.parse, .unsupported, span, _) =>
    span == ⟨before.utf8ByteSize, before.utf8ByteSize + ty.utf8ByteSize⟩
  | _ => false

#guard ["&T", "()", "(T)", "(T,)", "[T]", "[T; 1]", "*const T", "*mut T", "<T as Tr>::A"].all fun ty =>
  rejectsSelfTy "impl<T> " ty " {}" && rejectsSelfTy "impl " ty " where {}"

#guard (["impl<T> S<T> where T: Copy U: Copy {}", "impl<T> S<T>> {}", "impl<T> S<T>",
  "impl<T> S<T> {};", "impl<T> S<Item = u8> {}", "impl<'a> S<'a> {}", "impl<T> S<1> {}",
  "impl<T = u8> S<T> {}", "impl<T> S<T> where for<'a> T: Tr<'a> {}",
  "unsafe impl<T> Tr for S<T> {}", "impl<T> !Tr for S<T> {}",
  "impl<T> S<T> { fn f<X>() {} }", "impl<T> S<T> { fn f(&self) {} }",
  "impl<T> S<T> { const C: u8 = 0; }", "impl<T> S<T> { type A = u8; }"].all fun source =>
    (issue source).any fun (phase, _, _, _) => phase == .parse)

-- The function-only frontend used by Cell and Borrow lowering keeps its entry point.
#guard (parseFile "fn id<T>(x: T) -> T { x }").isOk
#guard (parseFile "impl<T> S<T> {} fn id<T>(x: T) -> T { x }").isOk == false

end Silmaril.Languages.Rust.Frontend
