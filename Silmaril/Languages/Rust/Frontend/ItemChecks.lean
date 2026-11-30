module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
import Silmaril.Languages.Rust.Grammar.ModuleBody.Thms
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Grammar.Visibility.Thms
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

/-! # General item AST and diagnostic regressions from source -/

namespace Silmaril.Languages.Rust.Frontend

private def name (start stop : Nat) (text : String) (raw : Bool := false) : Ident :=
  ⟨⟨start, stop⟩, text, raw⟩

private def attrPath (span : Span) (spelling : String) : AttributePath :=
  ⟨span, none, ⟨span, spelling⟩, []⟩

private def docAttr (span : Span) (style : AttributeStyle) (spelling : String) : Attribute :=
  ⟨span, span, style, span, span, none, attrPath span "doc",
    .equals span [.leaf span (.literal .string spelling)]⟩

private def emptyFn (start : Nat) : FnItem :=
  ⟨⟨start, start + 9⟩, name (start + 3) (start + 4) "f", [], [], none,
    ⟨⟨start + 7, start + 9⟩, [], none⟩⟩

private def bareAttr (start : Nat) (spelling : String) (inner : Bool := false) : Attribute :=
  let bracket := start + if inner then 2 else 1
  ⟨⟨start, bracket + 3⟩, ⟨start, start + 1⟩,
    if inner then .inner ⟨start + 1, bracket⟩ else .outer,
    ⟨bracket, bracket + 1⟩, ⟨bracket + 2, bracket + 3⟩, none,
    attrPath ⟨bracket + 1, bracket + 2⟩ spelling, .bare⟩

private def mixedSource :=
  "/*é*/ //! crate\n#![a]\n/// record\n#[b(x)]\npub(crate) struct r#gen {\n" ++
  "    /// field\n    pub(super) r#type: & /*ty*/ mut a::B<T>,\n    tag: ()\n}\n" ++
  "pub(self) struct Unit;\n#[c] pub use ::a::b::r#gen as r#type;\nuse self::d as _;\nfn f() {}\n"

private def firstFieldType : Ty :=
  .ref ⟨105, 125⟩ none .mutable
    (.multiPath ⟨118, 125⟩
      ⟨⟨name 118 119 "a", none⟩,
        ⟨⟨119, 121⟩, ⟨name 121 122 "B", some ⟨none, ⟨122, 123⟩,
          [.path ⟨123, 124⟩ (name 123 124 "T") []], [], ⟨124, 125⟩⟩⟩⟩, []⟩)

private def namedStruct : Decorated Item :=
  ⟨⟨[docAttr ⟨23, 33⟩ .outer "\" record\"",
      ⟨⟨34, 41⟩, ⟨34, 35⟩, .outer, ⟨35, 36⟩, ⟨40, 41⟩, none, attrPath ⟨36, 37⟩ "b",
        .delimited .paren ⟨37, 38⟩ ⟨39, 40⟩ [.leaf ⟨38, 39⟩ (.word "x")]⟩],
      some (.restricted ⟨42, 45⟩ ⟨45, 46⟩ .crate ⟨46, 51⟩ ⟨51, 52⟩)⟩,
    .structItem ⟨⟨53, 140⟩, ⟨53, 59⟩, name 60 65 "gen" true,
      .named ⟨66, 67⟩ ⟨139, 140⟩
        [⟨⟨[docAttr ⟨72, 81⟩ .outer "\" field\""],
           some (.restricted ⟨86, 89⟩ ⟨89, 90⟩ .super ⟨90, 95⟩ ⟨95, 96⟩)⟩,
          ⟨⟨97, 125⟩, name 97 103 "type" true, ⟨103, 104⟩, firstFieldType, some ⟨125, 126⟩⟩⟩,
         ⟨⟨[], none⟩, ⟨⟨131, 138⟩, name 131 134 "tag", ⟨134, 135⟩, .unit ⟨136, 138⟩, none⟩⟩]⟩⟩

private def aliasedImport : Decorated Item :=
  ⟨⟨[⟨⟨164, 168⟩, ⟨164, 165⟩, .outer, ⟨165, 166⟩, ⟨167, 168⟩, none,
        attrPath ⟨166, 167⟩ "c", .bare⟩], some (.pub ⟨169, 172⟩)⟩,
    .useItem ⟨⟨173, 201⟩, ⟨173, 176⟩,
      ⟨⟨177, 190⟩, some ⟨177, 179⟩, ⟨⟨179, 180⟩, "a"⟩,
        [⟨⟨180, 182⟩, ⟨⟨182, 183⟩, "b"⟩⟩, ⟨⟨183, 185⟩, ⟨⟨185, 190⟩, "r#gen"⟩⟩]⟩,
      some ⟨⟨191, 193⟩, .ident (name 194 200 "type" true)⟩, ⟨200, 201⟩⟩⟩

set_option maxRecDepth 4096 in
example : parseItemFile mixedSource = .ok
    ⟨⟨0, 230⟩, [docAttr ⟨7, 16⟩ (.inner ⟨7, 16⟩) "\" crate\"",
      ⟨⟨17, 22⟩, ⟨17, 18⟩, .inner ⟨18, 19⟩, ⟨19, 20⟩, ⟨21, 22⟩, none,
        attrPath ⟨20, 21⟩ "a", .bare⟩],
      [namedStruct,
       ⟨⟨[], some (.restricted ⟨141, 144⟩ ⟨144, 145⟩ .self ⟨145, 149⟩ ⟨149, 150⟩)⟩,
        .structItem ⟨⟨151, 163⟩, ⟨151, 157⟩, name 158 162 "Unit", .unit ⟨162, 163⟩⟩⟩,
       aliasedImport,
       ⟨⟨[], none⟩, .useItem ⟨⟨202, 219⟩, ⟨202, 205⟩,
          ⟨⟨206, 213⟩, none, ⟨⟨206, 210⟩, "self"⟩, [⟨⟨210, 212⟩, ⟨⟨212, 213⟩, "d"⟩⟩]⟩,
          some ⟨⟨214, 216⟩, .underscore ⟨217, 218⟩⟩, ⟨218, 219⟩⟩⟩,
       ⟨⟨[], none⟩, .fnItem (emptyFn 220)⟩]⟩ := by cbv

example : parseItemFile "struct Empty {} struct S { a: (), } use crate::X;" = .ok
    ⟨⟨0, 49⟩, [],
      [⟨⟨[], none⟩, .structItem ⟨⟨0, 15⟩, ⟨0, 6⟩, name 7 12 "Empty", .named ⟨13, 14⟩ ⟨14, 15⟩ []⟩⟩,
       ⟨⟨[], none⟩, .structItem ⟨⟨16, 35⟩, ⟨16, 22⟩, name 23 24 "S",
        .named ⟨25, 26⟩ ⟨34, 35⟩ [⟨⟨[], none⟩,
          ⟨⟨27, 32⟩, name 27 28 "a", ⟨28, 29⟩, .unit ⟨30, 32⟩, some ⟨32, 33⟩⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .useItem ⟨⟨36, 49⟩, ⟨36, 39⟩,
        ⟨⟨40, 48⟩, none, ⟨⟨40, 45⟩, "crate"⟩, [⟨⟨45, 47⟩, ⟨⟨47, 48⟩, "X"⟩⟩]⟩,
        none, ⟨48, 49⟩⟩⟩]⟩ := by cbv

private def nestedSource :=
  "/*é*/ #![f]\n#[m] pub(crate) mod r#gen {\n  //! café\n  #![i]\n" ++
  "  #[a] #[b] enum E {\n    #[x] #[y] pub U,\n    T(#[z] pub (), pub(self) u8,),\n" ++
  "    N { #[w] pub(super) r#type: (), },\n    Z(),\n    Q{}\n  }\n" ++
  "  mod inner { #[s] struct S; use a; fn f() {} }\n" ++
  "  #[path = \"ignored.rs\"] mod ext;\n}\nmod empty {}\nenum Empty {}\n"

private def nestedEnum : Decorated Item :=
  ⟨⟨[bareAttr 63 "a", bareAttr 68 "b"], none⟩,
    .enumItem ⟨⟨73, 197⟩, ⟨73, 77⟩, name 78 79 "E", ⟨80, 81⟩, ⟨196, 197⟩,
      [⟨⟨[bareAttr 86 "x", bareAttr 91 "y"], some (.pub ⟨96, 99⟩)⟩,
        ⟨⟨100, 101⟩, name 100 101 "U", .unit, some ⟨101, 102⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨107, 136⟩, name 107 108 "T",
         .tuple ⟨108, 109⟩ ⟨135, 136⟩
           [⟨⟨[bareAttr 109 "z"], some (.pub ⟨114, 117⟩)⟩,
             ⟨⟨118, 120⟩, .unit ⟨118, 120⟩, some ⟨120, 121⟩⟩⟩,
            ⟨⟨[], some (.restricted ⟨122, 125⟩ ⟨125, 126⟩ .self ⟨126, 130⟩ ⟨130, 131⟩)⟩,
             ⟨⟨132, 134⟩, .path ⟨132, 134⟩ (name 132 134 "u8") [], some ⟨134, 135⟩⟩⟩],
         some ⟨136, 137⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨142, 175⟩, name 142 143 "N",
         .named ⟨144, 145⟩ ⟨174, 175⟩
           [⟨⟨[bareAttr 146 "w"], some (.restricted ⟨151, 154⟩ ⟨154, 155⟩ .super ⟨155, 160⟩ ⟨160, 161⟩)⟩,
             ⟨⟨162, 172⟩, name 162 168 "type" true, ⟨168, 169⟩, .unit ⟨170, 172⟩, some ⟨172, 173⟩⟩⟩],
         some ⟨175, 176⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨181, 184⟩, name 181 182 "Z", .tuple ⟨182, 183⟩ ⟨183, 184⟩ [], some ⟨184, 185⟩⟩⟩,
       ⟨⟨[], none⟩, ⟨⟨190, 193⟩, name 190 191 "Q", .named ⟨191, 192⟩ ⟨192, 193⟩ [], none⟩⟩]⟩⟩

private def innerModule : Decorated Item :=
  ⟨⟨[], none⟩, .modItem ⟨⟨200, 245⟩, ⟨200, 203⟩, name 204 209 "inner",
    .inline ⟨210, 211⟩ ⟨244, 245⟩ []
      [⟨⟨[bareAttr 212 "s"], none⟩,
        .structItem ⟨⟨217, 226⟩, ⟨217, 223⟩, name 224 225 "S", .unit ⟨225, 226⟩⟩⟩,
       ⟨⟨[], none⟩, .useItem ⟨⟨227, 233⟩, ⟨227, 230⟩,
         ⟨⟨231, 232⟩, none, ⟨⟨231, 232⟩, "a"⟩, []⟩, none, ⟨232, 233⟩⟩⟩,
       ⟨⟨[], none⟩, .fnItem (emptyFn 234)⟩]⟩⟩

private def externalModule : Decorated Item :=
  ⟨⟨[⟨⟨248, 270⟩, ⟨248, 249⟩, .outer, ⟨249, 250⟩, ⟨269, 270⟩, none, attrPath ⟨250, 254⟩ "path",
      .equals ⟨255, 256⟩ [.leaf ⟨257, 269⟩ (.literal .string "\"ignored.rs\"")]⟩], none⟩,
    .modItem ⟨⟨271, 279⟩, ⟨271, 274⟩, name 275 278 "ext", .declaration ⟨278, 279⟩⟩⟩

set_option maxRecDepth 4096 in
example : parseItemFile nestedSource = .ok
    ⟨⟨0, 309⟩, [bareAttr 7 "f" true],
      [⟨⟨[bareAttr 13 "m"], some (.restricted ⟨18, 21⟩ ⟨21, 22⟩ .crate ⟨22, 27⟩ ⟨27, 28⟩)⟩,
        .modItem ⟨⟨29, 281⟩, ⟨29, 32⟩, name 33 38 "gen" true,
          .inline ⟨39, 40⟩ ⟨280, 281⟩
            [docAttr ⟨43, 52⟩ (.inner ⟨43, 52⟩) "\" café\"", bareAttr 55 "i" true]
            [nestedEnum, innerModule, externalModule]⟩⟩,
       ⟨⟨[], none⟩, .modItem ⟨⟨282, 294⟩, ⟨282, 285⟩, name 286 291 "empty",
         .inline ⟨292, 293⟩ ⟨293, 294⟩ [] []⟩⟩,
       ⟨⟨[], none⟩, .enumItem ⟨⟨295, 308⟩, ⟨295, 299⟩, name 300 305 "Empty",
         ⟨306, 307⟩, ⟨307, 308⟩, []⟩⟩]⟩ := by cbv

example : parseItemFile "enum E { A(T), } mod m { #![a] }" = .ok
    ⟨⟨0, 32⟩, [],
      [⟨⟨[], none⟩, .enumItem ⟨⟨0, 16⟩, ⟨0, 4⟩, name 5 6 "E", ⟨7, 8⟩, ⟨15, 16⟩,
         [⟨⟨[], none⟩, ⟨⟨9, 13⟩, name 9 10 "A", .tuple ⟨10, 11⟩ ⟨12, 13⟩
           [⟨⟨[], none⟩, ⟨⟨11, 12⟩, .path ⟨11, 12⟩ (name 11 12 "T") [], none⟩⟩], some ⟨13, 14⟩⟩⟩]⟩⟩,
       ⟨⟨[], none⟩, .modItem ⟨⟨17, 32⟩, ⟨17, 20⟩, name 21 22 "m",
         .inline ⟨23, 24⟩ ⟨31, 32⟩ [bareAttr 25 "a" true] []⟩⟩]⟩ := by cbv

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseItemPrefix stream.eofByte stream.trees

example : itemPrefix "pub fn f() {} struct S;" = .ok
    (⟨⟨[], some (.pub ⟨0, 3⟩)⟩, .fnItem (emptyFn 4)⟩,
      [.leaf ⟨14, 20⟩ (.word "struct"), .leaf ⟨21, 22⟩ (.word "S"),
        .leaf ⟨22, 23⟩ (.punct ';' .alone)]) := by cbv

example : itemPrefix "mod a { mod b; } enum E {}" = .ok
    (⟨⟨[], none⟩, .modItem ⟨⟨0, 16⟩, ⟨0, 3⟩, name 4 5 "a",
      .inline ⟨6, 7⟩ ⟨15, 16⟩ []
        [⟨⟨[], none⟩, .modItem ⟨⟨8, 14⟩, ⟨8, 11⟩, name 12 13 "b", .declaration ⟨13, 14⟩⟩⟩]⟩⟩,
      [.leaf ⟨17, 21⟩ (.word "enum"), .leaf ⟨22, 23⟩ (.word "E"),
        .group .brace ⟨24, 25⟩ ⟨25, 26⟩ []]) := by cbv

private def issue {α : Type} (result : Except Diagnostic α) : Option (Phase × ErrorCode × Span) :=
  match result with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

example : issue (parseItemFile "struct S; #![a]") = some (.parse, .unsupported, ⟨10, 15⟩) := by cbv
example : issue (parseItemFile "#[a] #![b] struct S;") = some (.parse, .unsupported, ⟨5, 10⟩) := by cbv
example : issue (parseItemFile "struct S { #![a] f: T }") = some (.parse, .unsupported, ⟨11, 16⟩) := by cbv
example : issue (itemPrefix "#![a] use a;") = some (.parse, .unsupported, ⟨0, 5⟩) := by cbv
example : issue (parseItemFile "pub #[a] struct S;") = some (.parse, .expected, ⟨4, 5⟩) := by cbv
example : issue (parseItemFile "struct S {} #[a]") = some (.parse, .expected, ⟨16, 16⟩) := by cbv
example : issue (parseItemFile "pub() struct S;") = some (.parse, .expected, ⟨4, 4⟩) := by cbv
example : issue (parseItemFile "pub(crate self) struct S;") = some (.parse, .expected, ⟨4, 9⟩) := by cbv
example : issue (parseItemFile "pub(in crate) struct S;") = some (.parse, .expected, ⟨4, 6⟩) := by cbv
example : issue (parseItemFile "struct gen;") = some (.parse, .expected, ⟨7, 10⟩) := by cbv
example : issue (parseItemFile "struct S { a T }") = some (.parse, .expected, ⟨13, 14⟩) := by cbv
example : issue (parseItemFile "struct S { a: T b: T }") = some (.parse, .expected, ⟨16, 17⟩) := by cbv
example : issue (parseItemFile "struct S { a: }") = some (.parse, .expected, ⟨14, 14⟩) := by cbv
example : issue (parseItemFile "struct S { a: (]") = some (.group, .mismatchedClose, ⟨15, 16⟩) := by cbv
example : issue (parseItemFile "use a: :b;") = some (.parse, .expected, ⟨5, 6⟩) := by cbv
example : issue (parseItemFile "use a::;") = some (.parse, .expected, ⟨7, 8⟩) := by cbv
example : issue (parseItemFile "use a::b as;") = some (.parse, .expected, ⟨11, 12⟩) := by cbv
example : issue (parseItemFile "use a::b") = some (.parse, .expected, ⟨8, 8⟩) := by cbv

example : issue (parseItemFile "enum E { A B }") = some (.parse, .expected, ⟨11, 12⟩) := by cbv
example : issue (parseItemFile "enum E { A,, }") = some (.parse, .expected, ⟨11, 12⟩) := by cbv
example : issue (parseItemFile "enum E { , }") = some (.parse, .expected, ⟨9, 10⟩) := by cbv
example : issue (parseItemFile "enum E<T> { A }") = some (.parse, .unsupported, ⟨6, 7⟩) := by cbv
example : issue (parseItemFile "enum E where T: X { A }") = some (.parse, .unsupported, ⟨7, 12⟩) := by cbv
example : issue (parseItemFile "enum E { A = 1 }") = some (.parse, .unsupported, ⟨11, 12⟩) := by cbv
example : issue (parseItemFile "enum E { A() = 1 }") = some (.parse, .unsupported, ⟨13, 14⟩) := by cbv
example : issue (parseItemFile "enum E { A { x T } }") = some (.parse, .expected, ⟨15, 16⟩) := by cbv
example : issue (parseItemFile "enum E { A(pub(in crate) T) }") = some (.parse, .expected, ⟨15, 17⟩) := by cbv
example : issue (parseItemFile "enum E { A(#![a] T) }") = some (.parse, .unsupported, ⟨11, 16⟩) := by cbv
example : issue (parseItemFile "enum E { #![a] A }") = some (.parse, .unsupported, ⟨9, 14⟩) := by cbv
example : issue (parseItemFile "enum E { #[a] }") = some (.parse, .expected, ⟨14, 14⟩) := by cbv
example : issue (parseItemFile "#[cfg(any())] enum E { A = 1 }") =
    some (.parse, .unsupported, ⟨25, 26⟩) := by cbv
example : issue (parseItemFile "mod m { struct S; #![a] }") = some (.parse, .unsupported, ⟨18, 23⟩) := by cbv
example : issue (parseItemFile "mod m { #[a] #![b] struct S; }") =
    some (.parse, .unsupported, ⟨13, 18⟩) := by cbv
example : issue (parseItemFile "mod m { #[a] }") = some (.parse, .expected, ⟨13, 13⟩) := by cbv
example : issue (parseItemFile "mod m { mod child }") = some (.parse, .expected, ⟨18, 18⟩) := by cbv
example : issue (parseItemFile "mod m //é") = some (.parse, .expected, ⟨10, 10⟩) := by cbv
example : issue (parseItemFile "mod m ( )") = some (.parse, .expected, ⟨6, 9⟩) := by cbv
example : issue (parseItemFile "mod m { enum E { A(] } }") = some (.group, .mismatchedClose, ⟨19, 20⟩) := by cbv
example : issue (parseItemFile "mod m { const C: u8 = 0; }") = some (.parse, .expected, ⟨8, 13⟩) := by cbv
example : issue (parseItemFile "unsafe mod m {}") = some (.parse, .unsupported, ⟨0, 6⟩) := by cbv
example : issue (parseItemFile "mod gen;") = some (.parse, .expected, ⟨4, 7⟩) := by cbv
example : issue (parseItemFile "mod m { mod n; };") = some (.parse, .expected, ⟨16, 17⟩) := by cbv

-- The proof identifies the same exact suffix and annotation spans used by the
-- item parser. The suffix is arbitrary.
example (suffix : List TokenTree) :
    Grammar.parseVisibilityPrefix
      (.leaf ⟨0, 3⟩ (.word "pub") ::
        .group .paren ⟨3, 4⟩ ⟨9, 10⟩ [.leaf ⟨4, 9⟩ (.word "crate")] :: suffix) =
      .ok (some (.restricted ⟨0, 3⟩ ⟨3, 4⟩ .crate ⟨4, 9⟩ ⟨9, 10⟩), suffix) :=
  Grammar.parseVisibilityPrefix_complete .crate

example (suffix : List TokenTree)
    (parseContents : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated Item)))
    (Contents : Nat → List TokenTree → List Attribute → List (Decorated Item) → Prop)
    (agree : ∀ eof children attrs items,
      parseContents eof children = .ok (attrs, items) ↔ Contents eof children attrs items)
    (empty : Contents 8 [] [] []) :
    Grammar.parseModuleBodyPrefix 99 parseContents (.group .brace ⟨7, 8⟩ ⟨8, 9⟩ [] :: suffix) =
      .ok (.inline ⟨7, 8⟩ ⟨8, 9⟩ [] [], suffix) :=
  (Grammar.parseModuleBodyPrefix_iff agree).mpr (.inline empty)

end Silmaril.Languages.Rust.Frontend
