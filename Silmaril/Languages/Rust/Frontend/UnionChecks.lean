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
meta import Silmaril.Languages.Rust.Frontend.Items

/-! # Rust 2024 union item regressions -/

namespace Silmaril.Languages.Rust.Frontend

private def bareAttr (start : Nat) (spelling : String) (inner : Bool := false) : Attribute :=
  let bracket := start + if inner then 2 else 1
  ⟨⟨start, bracket + 3⟩, ⟨start, start + 1⟩,
    if inner then .inner ⟨start + 1, bracket⟩ else .outer,
    ⟨bracket, bracket + 1⟩, ⟨bracket + 2, bracket + 3⟩, none,
    ⟨⟨bracket + 1, bracket + 2⟩, none, ⟨⟨bracket + 1, bracket + 2⟩, spelling⟩, []⟩, .bare⟩

private def docAttr (span : Span) (spelling : String) : Attribute :=
  ⟨span, span, .outer, span, span, none, ⟨span, none, ⟨span, "doc"⟩, []⟩,
    .equals span [.leaf span (.literal .string spelling)]⟩

private def nestedSource :=
  "mod a { mod b { #![i]\n/// café\n#[u]\npub(super) union r#gen {\n" ++
  "/// field\n#[f] pub(in crate::a) β: &mut T,\nr#type: [u8; 4],\n}\n" ++
  "struct S; } enum E {} }\nunion Empty {} \n"

private def nestedUnion : Decorated Item :=
  ⟨⟨[docAttr ⟨22, 31⟩ "\" café\"", bareAttr 32 "u"],
      some (.restricted ⟨37, 40⟩ ⟨40, 41⟩ .super ⟨41, 46⟩ ⟨46, 47⟩)⟩,
    .unionItem ⟨⟨48, 124⟩, ⟨48, 53⟩, ⟨⟨54, 59⟩, "gen", true⟩, ⟨60, 61⟩, ⟨123, 124⟩,
      [⟨⟨[docAttr ⟨62, 71⟩ "\" field\"", bareAttr 72 "f"],
          some (.restrictedIn ⟨77, 80⟩ ⟨80, 81⟩ ⟨81, 83⟩
            ⟨⟨84, 92⟩, none, ⟨⟨84, 89⟩, "crate"⟩, [⟨⟨89, 91⟩, ⟨⟨91, 92⟩, "a"⟩⟩]⟩ ⟨92, 93⟩)⟩,
        ⟨⟨94, 104⟩, ⟨⟨94, 96⟩, "β", false⟩, ⟨96, 97⟩,
          .ref ⟨98, 104⟩ none .mutable (.path ⟨103, 104⟩ ⟨⟨103, 104⟩, "T", false⟩ []),
          some ⟨104, 105⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨106, 121⟩, ⟨⟨106, 112⟩, "type", true⟩, ⟨112, 113⟩,
          .array ⟨114, 121⟩ ⟨114, 115⟩ (.path ⟨115, 117⟩ ⟨⟨115, 117⟩, "u8", false⟩ [])
            ⟨117, 118⟩ ⟨119, 120⟩ "4" ⟨120, 121⟩, some ⟨121, 122⟩⟩⟩]⟩⟩

set_option maxRecDepth 4096 in
example : parseItemFile nestedSource = .ok
    ⟨⟨0, 165⟩, [],
      [⟨⟨[], none⟩, .modItem ⟨⟨0, 148⟩, ⟨0, 3⟩, ⟨⟨4, 5⟩, "a", false⟩,
          .inline ⟨6, 7⟩ ⟨147, 148⟩ []
            [⟨⟨[], none⟩, .modItem ⟨⟨8, 136⟩, ⟨8, 11⟩, ⟨⟨12, 13⟩, "b", false⟩,
                .inline ⟨14, 15⟩ ⟨135, 136⟩ [bareAttr 16 "i" true]
                  [nestedUnion, ⟨⟨[], none⟩, .structItem
                    ⟨⟨125, 134⟩, ⟨125, 131⟩, ⟨⟨132, 133⟩, "S", false⟩, .unit ⟨133, 134⟩⟩⟩]⟩⟩,
             ⟨⟨[], none⟩, .enumItem
                ⟨⟨137, 146⟩, ⟨137, 141⟩, ⟨⟨142, 143⟩, "E", false⟩, ⟨144, 145⟩, ⟨145, 146⟩, []⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .unionItem
          ⟨⟨149, 163⟩, ⟨149, 154⟩, ⟨⟨155, 160⟩, "Empty", false⟩, ⟨161, 162⟩, ⟨162, 163⟩, []⟩⟩]⟩ := by cbv

example : nestedUnion.value.span = ⟨48, 124⟩ := rfl

example (suffix : List TokenTree) :
    Grammar.parseItemPrefix 40
      (.leaf ⟨0, 5⟩ (.word "union") :: .leaf ⟨6, 7⟩ (.word "U") ::
        .group .brace ⟨8, 9⟩ ⟨9, 10⟩ [] :: suffix) =
      .ok (⟨⟨[], none⟩, .unionItem ⟨⟨0, 10⟩, ⟨0, 5⟩, ⟨⟨6, 7⟩, "U", false⟩,
        ⟨8, 9⟩, ⟨9, 10⟩, []⟩⟩, suffix) := by cbv

#guard match parseItemFile
    "union!{} r#union!(); ::union![]; union::m!{} m::union!{} union union { union: u8 }" with
  | .ok ⟨_, [], [⟨_, .macroItem a⟩, ⟨_, .macroItem b⟩, ⟨_, .macroItem c⟩,
      ⟨_, .macroItem d⟩, ⟨_, .macroItem e⟩, ⟨_, .unionItem u⟩]⟩ =>
    [a, b, c, d, e].map (·.invocation.path.head.spelling) ==
        ["union", "r#union", "union", "union", "m"] &&
      c.invocation.path.leadingColonColon.isSome &&
      d.invocation.path.tail.map (·.segment.spelling) == ["m"] &&
      e.invocation.path.tail.map (·.segment.spelling) == ["union"] &&
      u.name.text == "union" && !u.name.raw &&
      (match u.fields with
       | [field] => field.value.name.text == "union" && field.value.commaSpan.isNone
       | _ => false)
  | _ => false

-- The legacy function parser also continues to admit weak and raw spellings.
example : (parseFile "fn union(r#union: union) {} fn r#union(union: r#union) {}").isOk = true := by cbv
example : (parseFile "fn union() {} union U {}").isOk = false := by cbv

-- Duplicate names and field type restrictions are checked after parsing in rustc.
#guard (parseItemFile "union U { a: String, a: u8 }").isOk

private def issue (source : String) : Option (Phase × ErrorCode × Span × String) :=
  match parseItemFile source with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span, d.message)

example : issue "union  " = some (.parse, .expected, ⟨7, 7⟩, "expected macro invocation bang") := by cbv
example : issue "union {}" = some (.parse, .expected, ⟨6, 8⟩, "expected macro invocation bang") := by cbv
example : issue "union gen {}" = some (.parse, .expected, ⟨6, 9⟩, "expected macro invocation bang") := by cbv
example : issue "union _ {}" = some (.parse, .expected, ⟨6, 7⟩, "expected macro invocation bang") := by cbv
example : issue "r#union U {}" = some (.parse, .expected, ⟨8, 9⟩, "expected macro invocation bang") := by cbv
example : issue "union U  " = some (.parse, .expected, ⟨9, 9⟩, "expected union field braces") := by cbv
example : issue "union U;" = some (.parse, .expected, ⟨7, 8⟩, "expected union field braces") := by cbv
example : issue "union U(u8);" = some (.parse, .expected, ⟨7, 11⟩, "expected union field braces") := by cbv
#guard !(parseItemFile "union U {};").isOk

private def unsupportedHeader := "union generics and where clauses are outside this fragment"

example : issue "union U<T> { x: T }" = some (.parse, .unsupported, ⟨7, 8⟩, unsupportedHeader) := by cbv
example : issue "mod m { union U where u8: Copy {} }" =
    some (.parse, .unsupported, ⟨16, 21⟩, unsupportedHeader) := by cbv
example : issue "union U { , }" = some (.parse, .expected, ⟨10, 11⟩, "expected identifier") := by cbv
example : issue "union U { a: u8,, }" = some (.parse, .expected, ⟨16, 17⟩, "expected identifier") := by cbv
example : issue "union U { a: u8 b: u8 }" =
    some (.parse, .expected, ⟨16, 17⟩, "expected , or end of union fields") := by cbv
example : issue "union U { #![a] x: u8 }" =
    some (.parse, .unsupported, ⟨10, 15⟩, "expected an outer attribute") := by cbv
#guard !(parseItemFile "union U { pub(in) x: u8 }").isOk

end Silmaril.Languages.Rust.Frontend
