module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.ExternBlock
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Defs
import Silmaril.Languages.Rust.Grammar.ExternBlock.Thms
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
meta import Silmaril.Languages.Rust.Grammar.ExternBlock

/-! # Standalone Rust extern-block parser regressions -/

namespace Silmaril.Languages.Rust.Grammar

private def grouped (source : String) : Except Diagnostic TokenStream :=
  (lex source).bind group

private def blockPrefix (source : String) : Except Diagnostic (ExternBlock × List TokenTree) := do
  let stream ← grouped source
  parseExternBlockPrefix stream.eofByte stream.trees

private def typeAt (span : Span) (name : String) : Ty := .path span ⟨span, name, false⟩ []

example : blockPrefix ("/*é*/ unsafe extern \"C\" { safe fn r#safe(x: u8) -> u8; " ++
    "unsafe static mut COUNTER: *mut u8; static safe: [u8; 1]; fn f(); } next!{}") =
  .ok (⟨⟨7, 123⟩, ⟨7, 13⟩, ⟨14, 20⟩, some ⟨⟨21, 24⟩, "\"C\""⟩, ⟨25, 26⟩, ⟨122, 123⟩,
    [⟨⟨27, 55⟩, [], some (.safe ⟨27, 31⟩),
        .function ⟨⟨32, 34⟩, ⟨⟨35, 41⟩, "safe", true⟩, ⟨41, 42⟩, ⟨47, 48⟩,
          [⟨⟨42, 47⟩, .named ⟨⟨42, 43⟩, "x", false⟩, ⟨43, 44⟩, typeAt ⟨45, 47⟩ "u8", none⟩],
          some (⟨49, 51⟩, .path ⟨52, 54⟩ ⟨⟨52, 54⟩, "u8", false⟩ [])⟩, ⟨54, 55⟩, none⟩,
     ⟨⟨56, 91⟩, [], some (.«unsafe» ⟨56, 62⟩),
        .static ⟨63, 69⟩ (some ⟨70, 73⟩) ⟨⟨74, 81⟩, "COUNTER", false⟩ ⟨81, 82⟩
          (.rawPtr ⟨83, 90⟩ ⟨83, 84⟩ ⟨84, 87⟩ .mutable (.path ⟨88, 90⟩ ⟨⟨88, 90⟩, "u8", false⟩ [])),
        ⟨90, 91⟩, none⟩,
     ⟨⟨92, 113⟩, [], none,
        .static ⟨92, 98⟩ none ⟨⟨99, 103⟩, "safe", false⟩ ⟨103, 104⟩
          (.array ⟨105, 112⟩ ⟨105, 106⟩ (.path ⟨106, 108⟩ ⟨⟨106, 108⟩, "u8", false⟩ [])
            ⟨108, 109⟩ ⟨110, 111⟩ "1" ⟨111, 112⟩), ⟨112, 113⟩, none⟩,
     ⟨⟨114, 121⟩, [], none,
        .function ⟨⟨114, 116⟩, ⟨⟨117, 118⟩, "f", false⟩, ⟨118, 119⟩, ⟨119, 120⟩, [], none⟩,
        ⟨120, 121⟩, none⟩]⟩,
    [.leaf ⟨124, 128⟩ (.word "next"), .leaf ⟨128, 129⟩ (.punct '!' .alone),
      .group .brace ⟨129, 130⟩ ⟨130, 131⟩ []]) := by cbv

example : blockPrefix "unsafe extern {}" =
  .ok (⟨⟨0, 16⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨15, 16⟩, []⟩, []) := by cbv

example : blockPrefix
      "/*é*/ unsafe extern \"C\" { pub safe fn f(_: u8, r#mut: u16, _: *const u8,) -> (); fn g(); } next!{}" =
    .ok (⟨⟨7, 91⟩, ⟨7, 13⟩, ⟨14, 20⟩, some ⟨⟨21, 24⟩, "\"C\""⟩, ⟨25, 26⟩, ⟨90, 91⟩,
      [⟨⟨31, 81⟩, [], some (.safe ⟨31, 35⟩),
        .function ⟨⟨36, 38⟩, ⟨⟨39, 40⟩, "f", false⟩, ⟨40, 41⟩, ⟨73, 74⟩,
          [⟨⟨41, 46⟩, .wildcard ⟨41, 42⟩, ⟨42, 43⟩, typeAt ⟨44, 46⟩ "u8", some ⟨46, 47⟩⟩,
           ⟨⟨48, 58⟩, .named ⟨⟨48, 53⟩, "mut", true⟩, ⟨53, 54⟩, typeAt ⟨55, 58⟩ "u16", some ⟨58, 59⟩⟩,
           ⟨⟨60, 72⟩, .wildcard ⟨60, 61⟩, ⟨61, 62⟩,
             .rawPtr ⟨63, 72⟩ ⟨63, 64⟩ ⟨64, 69⟩ .immutable (typeAt ⟨70, 72⟩ "u8"), some ⟨72, 73⟩⟩],
          some (⟨75, 77⟩, .unit ⟨78, 80⟩)⟩, ⟨80, 81⟩, some (.pub ⟨27, 30⟩)⟩,
       ⟨⟨82, 89⟩, [], none, .function ⟨⟨82, 84⟩, ⟨⟨85, 86⟩, "g", false⟩, ⟨86, 87⟩, ⟨87, 88⟩, [], none⟩,
         ⟨88, 89⟩, none⟩]⟩,
      [.leaf ⟨92, 96⟩ (.word "next"), .leaf ⟨96, 97⟩ (.punct '!' .alone),
        .group .brace ⟨97, 98⟩ ⟨98, 99⟩ []]) := by cbv

#guard ["\"system\"", "\"x-未知\"", "\"\\x43\"", "r\"C\"", "r##\"C\"#\"##"].all fun spelling =>
  match blockPrefix ("unsafe extern " ++ spelling ++ " {}") with
  | .ok (⟨_, _, _, some abi, _, _, []⟩, []) =>
    abi.spelling == spelling && abi.span == ⟨14, 14 + spelling.utf8ByteSize⟩
  | _ => false

#guard match blockPrefix "unsafe extern { #[a] /// doc\n safe static X: u8; }" with
  | .ok (⟨_, _, _, none, _, _, [⟨span, [attr, doc], some (.safe qualifier), .static .., semi, none⟩]⟩, []) =>
    attr.path.head.spelling == "a" && attr.span == ⟨16, 20⟩ &&
    doc.path.head.spelling == "doc" && doc.span == ⟨21, 28⟩ &&
    span == ⟨30, 48⟩ && qualifier == ⟨30, 34⟩ && semi == ⟨47, 48⟩
  | _ => false

#guard match blockPrefix "unsafe extern { unsafe fn safe(); safe static mut r#unsafe: Unknown; }" with
  | .ok (⟨_, _, _, none, _, _,
      [⟨_, [], some (.«unsafe» _), .function header, _, none⟩,
       ⟨_, [], some (.safe _), .static _ (some _) name _ (.path _ ty []), _, none⟩]⟩, []) =>
    header.name.text == "safe" && !header.name.raw &&
    name.text == "unsafe" && name.raw && ty.text == "Unknown"
  | _ => false

private def failsAt (source : String) (code : ErrorCode) (span : Span) : Bool :=
  match blockPrefix source with
  | .error d => d.phase == .parse && d.code == code && d.span == span
  | .ok _ => false

-- Child EOF comes from each closing delimiter, including the function's parameter group.
#guard failsAt "unsafe extern { fn f() } next" .expected ⟨23, 23⟩
#guard failsAt "unsafe extern { static X: } next" .expected ⟨26, 26⟩
#guard failsAt "unsafe extern { static X: u8 } next" .expected ⟨29, 29⟩
#guard failsAt "unsafe extern { fn f(x:) ; } next" .expected ⟨23, 23⟩
#guard failsAt "unsafe extern { fn f(_:); } next" .expected ⟨23, 23⟩
#guard failsAt "unsafe extern { safe } next" .expected ⟨21, 21⟩
#guard failsAt "unsafe extern \"C\"" .expected ⟨17, 17⟩

#guard failsAt "unsafe extern \"C\"suffix {}" .unsupported ⟨14, 23⟩
#guard failsAt "unsafe extern r##\"C\"##suffix {}" .unsupported ⟨14, 28⟩
#guard failsAt "unsafe extern { fn f() {} } next" .unsupported ⟨23, 25⟩
#guard failsAt "unsafe extern { static X: u8 = 0; }" .expected ⟨29, 30⟩
#guard failsAt "unsafe extern { static X::u8; }" .expected ⟨24, 25⟩
#guard failsAt "unsafe extern { fn f(mut x: u8); }" .unsupported ⟨21, 26⟩
#guard failsAt "unsafe extern { fn f(_::u8); } next" .expected ⟨22, 23⟩
#guard failsAt "unsafe extern { fn f(_: u8 _: u8); }" .expected ⟨27, 28⟩
#guard failsAt "unsafe extern { fn f(_: u8,,); }" .expected ⟨27, 28⟩
#guard failsAt "unsafe extern { fn f(_: u8) - > (); }" .expected ⟨28, 29⟩
#guard failsAt "unsafe extern { fn f(_: u8) {} }" .unsupported ⟨28, 30⟩
#guard failsAt "unsafe extern { fn f(x: u8, _: u8, r#x: u16); }" .expected ⟨35, 38⟩

private def isParseError (source : String) : Bool :=
  match blockPrefix source with
  | .error d => d.phase == .parse
  | .ok _ => false

#guard [
  "extern {}", "r#unsafe extern {}", "unsafe r#extern {}", "unsafe extern ()", "unsafe extern [fn f();]",
  "unsafe extern b\"C\" {}", "unsafe extern c\"C\" {}", "unsafe extern 123 {}",
  "unsafe extern crate core;", "unsafe extern \"C\" fn f() {}", "unsafe { extern {} }",
  "unsafe extern { ; }", "unsafe extern { fn f(); ; }", "unsafe extern { fn f() { return; } }",
  "unsafe extern { static X u8; }", "unsafe extern { static r#mut X: u8; }",
  "unsafe extern { r#safe fn f(); }", "unsafe extern { r#unsafe static X: u8; }",
  "unsafe extern { safe unsafe fn f(); }", "unsafe extern { unsafe safe static X: u8; }",
  "unsafe extern { r#fn f(); }", "unsafe extern { r#static X: u8; }",
  "unsafe extern { const fn f(); }", "unsafe extern { async fn f(); }",
  "unsafe extern { extern \"C\" fn f(); }", "unsafe extern { fn f(_); }",
  "unsafe extern { fn f(mut _: u8); }", "unsafe extern { fn f(&self); }",
  "unsafe extern { fn f(ref x: u8); }", "unsafe extern { fn f((x, _): (u8, u8)); }",
  "unsafe extern { fn f(Some(x): Option<u8>); }", "unsafe extern { fn f(#[a] _: u8); }",
  "unsafe extern { fn f<T>(x: T); }", "unsafe extern { fn f() where T: Copy; }",
  "unsafe extern \"C\" { fn f(x: i32, ...); }", "unsafe extern { type Opaque; }",
  "unsafe extern { declare!(); }", "unsafe extern { pub(crate) declare!(); }",
  "unsafe extern { #![a] fn f(); }", "unsafe extern { fn f(); #![a] }",
  "unsafe extern { #[a] }", "#[a] unsafe extern {}"].all isParseError

private def correspondenceSource := "unsafe extern r#\"C\"# { pub(crate) safe fn f(_: u8,); } z"

private def correspondenceBlock : ExternBlock :=
  ⟨⟨0, 54⟩, ⟨0, 6⟩, ⟨7, 13⟩, some ⟨⟨14, 20⟩, "r#\"C\"#"⟩, ⟨21, 22⟩, ⟨53, 54⟩,
    [⟨⟨34, 52⟩, [], some (.safe ⟨34, 38⟩),
      .function ⟨⟨39, 41⟩, ⟨⟨42, 43⟩, "f", false⟩, ⟨43, 44⟩, ⟨50, 51⟩,
        [⟨⟨44, 49⟩, .wildcard ⟨44, 45⟩, ⟨45, 46⟩, typeAt ⟨47, 49⟩ "u8", some ⟨49, 50⟩⟩], none⟩, ⟨51, 52⟩,
      some (.restricted ⟨23, 26⟩ ⟨26, 27⟩ .crate ⟨27, 32⟩ ⟨32, 33⟩)⟩]⟩

private def correspondenceRest : List TokenTree := [.leaf ⟨55, 56⟩ (.word "z")]

private theorem correspondenceParse :
    blockPrefix correspondenceSource = .ok (correspondenceBlock, correspondenceRest) := by cbv

example : match grouped correspondenceSource with
    | .error _ => False
    | .ok stream => ExternBlockPrefix productionForeignMemberGrammar stream.trees
        correspondenceBlock correspondenceRest := by
  have parsed := correspondenceParse
  unfold blockPrefix at parsed
  cases sourceResult : grouped correspondenceSource with
  | error => simp [sourceResult, bind, Except.bind] at parsed
  | ok stream =>
    apply parseExternBlockPrefix_sound (eofByte := stream.eofByte)
    simpa [sourceResult, bind, Except.bind] using parsed

-- Completeness on an empty body needs only the ABI rule and the empty member rule.
example (eofByte : Nat) (rest : List TokenTree) :
    parseExternBlockPrefix eofByte
      (.leaf ⟨0, 6⟩ (.word "unsafe") :: .leaf ⟨7, 13⟩ (.word "extern") ::
        .leaf ⟨14, 17⟩ (.literal .string "\"C\"") :: .group .brace ⟨18, 19⟩ ⟨19, 20⟩ [] :: rest) =
      .ok (⟨⟨0, 20⟩, ⟨0, 6⟩, ⟨7, 13⟩, some ⟨⟨14, 17⟩, "\"C\""⟩,
        ⟨18, 19⟩, ⟨19, 20⟩, []⟩, rest) := by
  apply parseExternBlockPrefix_complete
  exact .block (.ordinary (by cbv)) .nil

private def publicFnChildren : List TokenTree :=
  [.leaf ⟨25, 26⟩ (.word "_"), .leaf ⟨26, 27⟩ (.punct ':' .alone),
    .leaf ⟨28, 30⟩ (.word "u8"), .leaf ⟨30, 31⟩ (.punct ',' .alone)]

private def publicFnTokens : List TokenTree :=
  [.leaf ⟨20, 22⟩ (.word "fn"), .leaf ⟨23, 24⟩ (.word "f"),
    .group .paren ⟨24, 25⟩ ⟨31, 32⟩ publicFnChildren, .leaf ⟨32, 33⟩ (.punct ';' .alone)]

private def wildcardParam : ForeignParam :=
  ⟨⟨25, 30⟩, .wildcard ⟨25, 26⟩, ⟨26, 27⟩, typeAt ⟨28, 30⟩ "u8", none⟩

private def publicFn : ForeignFnHeader :=
  ⟨⟨20, 22⟩, ⟨⟨23, 24⟩, "f", false⟩, ⟨24, 25⟩, ⟨31, 32⟩,
    [{wildcardParam with commaSpan := some ⟨30, 31⟩}], none⟩

example (eofByte : Nat) (rest : List TokenTree) :
    parseExternBlockPrefix eofByte
      (.leaf ⟨0, 6⟩ (.word "unsafe") :: .leaf ⟨7, 13⟩ (.word "extern") ::
        .group .brace ⟨14, 15⟩ ⟨34, 35⟩ (.leaf ⟨16, 19⟩ (.word "pub") :: publicFnTokens) :: rest) =
      .ok (⟨⟨0, 35⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨34, 35⟩,
        [⟨⟨20, 33⟩, [], none, .function publicFn, ⟨32, 33⟩, some (.pub ⟨16, 19⟩)⟩]⟩, rest) := by
  have visibility : VisibilityPrefix (.leaf ⟨16, 19⟩ (.word "pub") :: publicFnTokens)
      (some (.pub ⟨16, 19⟩)) publicFnTokens := .bare (by intro _ _ _ _ h; cases h)
  have written : ForeignParamPatternPrefix productionForeignMemberGrammar 31 publicFnChildren
      (.wildcard ⟨25, 26⟩) [.leaf ⟨26, 27⟩ (.punct ':' .alone), .leaf ⟨28, 30⟩ (.word "u8"),
        .leaf ⟨30, 31⟩ (.punct ',' .alone)] := .wildcard
  have typed : productionForeignMemberGrammar.ty 31
      [.leaf ⟨28, 30⟩ (.word "u8"), .leaf ⟨30, 31⟩ (.punct ',' .alone)]
      (typeAt ⟨28, 30⟩ "u8") [.leaf ⟨30, 31⟩ (.punct ',' .alone)] := by cbv
  have parameter : ForeignParamPrefix productionForeignMemberGrammar 31 publicFnChildren
      wildcardParam [.leaf ⟨30, 31⟩ (.punct ',' .alone)] :=
    .param written (by rintro ⟨_, _, separator⟩; cases separator) typed
  have parameters : ForeignParams productionForeignMemberGrammar 31 publicFnChildren.length
      [] publicFnChildren publicFn.params := .comma parameter .wildcard .nil
  have declaration : ForeignDeclarationPrefix productionForeignMemberGrammar 34 publicFnTokens
      (.function publicFn) ⟨32, 33⟩ [] :=
    .function (by cbv) parameters (.omitted (by intro _ _ _ h; cases h))
  apply parseExternBlockPrefix_complete
  exact .block .omitted (.cons (.item (qualifier := []) (by cbv) visibility .omitted declaration) .nil)

/-- info: 'Silmaril.Languages.Rust.Grammar.parseExternBlockPrefix_sound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseExternBlockPrefix_sound

/-- info: 'Silmaril.Languages.Rust.Grammar.parseExternBlockPrefix_complete' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseExternBlockPrefix_complete

end Silmaril.Languages.Rust.Grammar
