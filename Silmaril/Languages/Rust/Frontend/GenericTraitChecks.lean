module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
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
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid
meta import Silmaril.Languages.Rust.Frontend.Items

/-! # Rust 2024 generic traits through the shared item frontend -/

namespace Silmaril.Languages.Rust.Frontend

set_option maxRecDepth 4096

private def identAt (start stop : Nat) (text : String) : Ident :=
  ⟨⟨start, stop⟩, text, false⟩

private def typeAt (start stop : Nat) (text : String) : Ty :=
  .path ⟨start, stop⟩ (identAt start stop text) []

private def writtenType (start stop : Nat) (text : String) : GenericSpelling Ty :=
  ⟨typeAt start stop text, [.leaf ⟨start, stop⟩ (.word text)]⟩

private def copyPredicate (start colon bound : Nat) (text : String) : GenericListEntry WherePredicate :=
  let copySpan : Span := ⟨bound, bound + 4⟩
  let path : SourcePath Ty := ⟨copySpan, none, ⟨.ident (identAt bound (bound + 4) "Copy"), none⟩, []⟩
  ⟨.type ⟨start, bound + 4⟩ (writtenType start colon text)
    ⟨⟨colon, bound + 4⟩, ⟨colon, colon + 1⟩,
      [⟨.trait ⟨copySpan, none, none, ⟨path, [.leaf copySpan (.word "Copy")]⟩⟩, none⟩]⟩,
    some ⟨bound + 4, bound + 5⟩⟩

private def bareAttr (start : Nat) (text : String) (inner : Bool := false) : Attribute :=
  let bracket := start + if inner then 2 else 1
  let nameSpan : Span := ⟨bracket + 1, bracket + 2⟩
  ⟨⟨start, bracket + 3⟩, ⟨start, start + 1⟩,
    if inner then .inner ⟨start + 1, bracket⟩ else .outer,
    ⟨bracket, bracket + 1⟩, ⟨bracket + 2, bracket + 3⟩, none,
    ⟨nameSpan, none, ⟨nameSpan, text⟩, []⟩, .bare⟩

private def paramAt (nameStart typeStart : Nat) : Param :=
  ⟨⟨nameStart, typeStart + 2⟩,
    ⟨⟨nameStart, nameStart + 1⟩, identAt nameStart (nameStart + 1) "x", .immutable⟩,
    typeAt typeStart (typeStart + 2) "β"⟩

private def decoratedTrait : Decorated Item :=
  ⟨⟨[bareAttr 0 "o"], some (.restricted ⟨5, 8⟩ ⟨8, 9⟩ .crate ⟨9, 14⟩ ⟨14, 15⟩)⟩,
    .genericTraitItem ⟨⟨16, 129⟩, ⟨16, 21⟩, ⟨⟨22, 27⟩, "gen", true⟩,
      some ⟨⟨27, 48⟩, ⟨27, 28⟩,
        [⟨.type ⟨28, 30⟩ (identAt 28 30 "β") none, some ⟨30, 31⟩⟩,
         ⟨.const ⟨32, 46⟩ ⟨32, 37⟩ (identAt 38 39 "N") ⟨39, 40⟩ (writtenType 41 46 "usize"),
           some ⟨46, 47⟩⟩], ⟨47, 48⟩⟩,
      some ⟨⟨49, 64⟩, ⟨49, 54⟩, [copyPredicate 55 57 59 "β"]⟩,
      ⟨⟨65, 66⟩, ⟨128, 129⟩, [bareAttr 67 "i" true],
        [⟨⟨[bareAttr 73 "a"], none⟩, ⟨⟨78, 101⟩,
          ⟨⟨78, 80⟩, ⟨⟨81, 87⟩, "type", true⟩, ⟨87, 88⟩, ⟨93, 94⟩,
            [paramAt 88 91], some (⟨95, 97⟩, typeAt 98 100 "β")⟩,
          .declaration ⟨100, 101⟩⟩⟩,
         ⟨⟨[], none⟩, ⟨⟨102, 127⟩,
           ⟨⟨102, 104⟩, identAt 105 108 "get", ⟨108, 109⟩, ⟨114, 115⟩,
             [paramAt 109 112], some (⟨116, 118⟩, typeAt 119 121 "β")⟩,
           .definition ⟨122, 123⟩ ⟨126, 127⟩ ⟨⟨122, 127⟩, [],
             some (.path ⟨124, 125⟩ (identAt 124 125 "x") [])⟩⟩⟩]⟩⟩⟩

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseItemPrefix stream.eofByte stream.trees

example : itemPrefix ("#[o] pub(crate) trait r#gen<β, const N: usize,> where β: Copy, " ++
      "{ #![i] #[a] fn r#type(x: β) -> β; fn get(x: β) -> β { x } } struct Tail;") =
    .ok (decoratedTrait, [.leaf ⟨130, 136⟩ (.word "struct"), .leaf ⟨137, 141⟩ (.word "Tail"),
      .leaf ⟨141, 142⟩ (.punct ';' .alone)]) := by cbv

example : decoratedTrait.value.span = ⟨16, 129⟩ := rfl

example (suffix : List TokenTree) : Grammar.parseItemPrefix 40
    (.leaf ⟨0, 5⟩ (.word "trait") :: .leaf ⟨6, 7⟩ (.word "E") ::
      .leaf ⟨7, 8⟩ (.punct '<' .alone) :: .leaf ⟨8, 9⟩ (.word "T") ::
      .leaf ⟨9, 10⟩ (.punct '>' .alone) :: .group .brace ⟨11, 12⟩ ⟨12, 13⟩ [] :: suffix) =
    .ok (⟨⟨[], none⟩, .genericTraitItem ⟨⟨0, 13⟩, ⟨0, 5⟩, identAt 6 7 "E",
      some ⟨⟨7, 10⟩, ⟨7, 8⟩, [⟨.type ⟨8, 9⟩ (identAt 8 9 "T") none, none⟩], ⟨9, 10⟩⟩,
      none, ⟨⟨11, 12⟩, ⟨12, 13⟩, [], []⟩⟩⟩, suffix) := by cbv

example : parseItemFile "trait E<> {} mod m { trait W where u8: Copy, {} trait Plain {} } trait Z where {}" =
    .ok ⟨⟨0, 81⟩, [],
      [⟨⟨[], none⟩, .genericTraitItem ⟨⟨0, 12⟩, ⟨0, 5⟩, identAt 6 7 "E",
        some ⟨⟨7, 9⟩, ⟨7, 8⟩, [], ⟨8, 9⟩⟩, none, ⟨⟨10, 11⟩, ⟨11, 12⟩, [], []⟩⟩⟩,
       ⟨⟨[], none⟩, .modItem ⟨⟨13, 64⟩, ⟨13, 16⟩, identAt 17 18 "m", .inline ⟨19, 20⟩ ⟨63, 64⟩ []
          [⟨⟨[], none⟩, .genericTraitItem ⟨⟨21, 47⟩, ⟨21, 26⟩, identAt 27 28 "W", none,
            some ⟨⟨29, 44⟩, ⟨29, 34⟩, [copyPredicate 35 37 39 "u8"]⟩, ⟨⟨45, 46⟩, ⟨46, 47⟩, [], []⟩⟩⟩,
           ⟨⟨[], none⟩, .traitItem ⟨⟨48, 62⟩, ⟨48, 53⟩, identAt 54 59 "Plain", ⟨⟨60, 61⟩, ⟨61, 62⟩, [], []⟩⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .genericTraitItem ⟨⟨65, 81⟩, ⟨65, 70⟩, identAt 71 72 "Z", none,
         some ⟨⟨73, 78⟩, ⟨73, 78⟩, []⟩, ⟨⟨79, 80⟩, ⟨80, 81⟩, [], []⟩⟩⟩]⟩ := by cbv

#guard match parseItemFile "mod m { /// Trait docs\n pub(super) trait T<'a, X> where X: 'a { fn f(x: &'a X); } }" with
  | .ok ⟨_, _, [⟨_, .modItem ⟨_, _, _, .inline _ _ []
      [⟨⟨[doc], some (.restricted _ _ .super _ _)⟩, .genericTraitItem
        ⟨_, _, _, some ⟨_, _, [⟨.lifetime .., _⟩, ⟨.type .., _⟩], _⟩,
          some ⟨_, _, [⟨.type _ _ ⟨_, _, [⟨.lifetime _, _⟩]⟩, _⟩]⟩,
          ⟨_, _, [], [⟨_, ⟨_, _, .declaration _⟩⟩]⟩⟩⟩]⟩⟩]⟩ => doc.path.head.spelling == "doc"
  | _ => false

private def issue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match parseItemFile source with
  | .error d => some (d.phase, d.code, d.span, d.message)
  | .ok _ => none

example : issue "trait T<X,,Y> {}" =
    some (.parse, .expected, ⟨10, 11⟩, "expected identifier") := by cbv
example : issue "trait T<X> where , {}" =
    some (.parse, .expected, ⟨17, 18⟩, "expected identifier") := by cbv
example : issue "trait T<X> where X: Copy Next: Copy {}" =
    some (.parse, .expected, ⟨25, 29⟩, "expected + or end of bounds") := by cbv
example : issue "trait T<X>> {}" =
    some (.parse, .expected, ⟨10, 11⟩, "expected associated item braces") := by cbv
example : issue "trait T<X> where X: Copy" =
    some (.parse, .expected, ⟨24, 24⟩, "expected associated item braces") := by cbv
example : issue "trait T<X> where X: Copy;" =
    some (.parse, .expected, ⟨24, 25⟩, "expected associated item braces") := by cbv
example : issue "mod m { trait T<X> where X: Copy }" =
    some (.parse, .expected, ⟨33, 33⟩, "expected associated item braces") := by cbv
example : issue "trait T<X> {fn f()} mod m {}" =
    some (.parse, .expected, ⟨18, 18⟩, "expected brace group or ;") := by cbv

#guard (["trait T<X>: Super where X: Copy {}", "unsafe trait T<X> {}", "auto trait T where {}",
  "trait Alias<X> = Copy;", "trait Alias<X> = Copy where X: Copy;",
  "trait T<X> { fn f<Y>(); }", "trait T<X> { fn f(&self); }", "trait T<X = u8> {}",
  "trait T<X> where for<'a> X: Bound<'a> {}"].all fun source =>
    (issue source).any fun (phase, _, _, _) => phase == .parse)

example : (parseItemFile "trait T<X> {").mapError (fun d => (d.phase, d.code, d.span, d.relatedSpan)) =
    .error (.group, .unclosedGroup, ⟨12, 12⟩, some ⟨11, 12⟩) := by cbv

end Silmaril.Languages.Rust.Frontend
