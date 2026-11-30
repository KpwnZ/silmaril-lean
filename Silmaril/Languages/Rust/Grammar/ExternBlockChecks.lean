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

example : blockPrefix ("/*é*/ unsafe extern \"C\" { safe fn r#safe(x: u8) -> u8; " ++
    "unsafe static mut COUNTER: *mut u8; static safe: [u8; 1]; fn f(); } next!{}") =
  .ok (⟨⟨7, 123⟩, ⟨7, 13⟩, ⟨14, 20⟩, some ⟨⟨21, 24⟩, "\"C\""⟩, ⟨25, 26⟩, ⟨122, 123⟩,
    [⟨⟨27, 55⟩, [], some (.safe ⟨27, 31⟩),
        .function ⟨⟨32, 34⟩, ⟨⟨35, 41⟩, "safe", true⟩, ⟨41, 42⟩, ⟨47, 48⟩,
          [⟨⟨42, 47⟩, ⟨⟨42, 43⟩, ⟨⟨42, 43⟩, "x", false⟩, .immutable⟩,
            .path ⟨45, 47⟩ ⟨⟨45, 47⟩, "u8", false⟩ []⟩],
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
#guard failsAt "unsafe extern { safe } next" .expected ⟨21, 21⟩
#guard failsAt "unsafe extern \"C\"" .expected ⟨17, 17⟩

#guard failsAt "unsafe extern \"C\"suffix {}" .unsupported ⟨14, 23⟩
#guard failsAt "unsafe extern r##\"C\"##suffix {}" .unsupported ⟨14, 28⟩
#guard failsAt "unsafe extern { fn f() {} } next" .unsupported ⟨23, 25⟩
#guard failsAt "unsafe extern { static X: u8 = 0; }" .expected ⟨29, 30⟩
#guard failsAt "unsafe extern { static X::u8; }" .expected ⟨24, 25⟩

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
  "unsafe extern { extern \"C\" fn f(); }", "unsafe extern { fn f(_: u8); }",
  "unsafe extern { fn f(mut x: u8); }", "unsafe extern { fn f(&self); }",
  "unsafe extern { fn f<T>(x: T); }", "unsafe extern { fn f() where T: Copy; }",
  "unsafe extern \"C\" { fn f(x: i32, ...); }", "unsafe extern { type Opaque; }",
  "unsafe extern { declare!(); }", "unsafe extern { pub(crate) declare!(); }",
  "unsafe extern { #![a] fn f(); }", "unsafe extern { fn f(); #![a] }",
  "unsafe extern { #[a] }", "#[a] unsafe extern {}"].all isParseError

private def correspondenceSource := "unsafe extern r#\"C\"# { pub(crate) safe fn f(); } z"

private def correspondenceBlock : ExternBlock :=
  ⟨⟨0, 48⟩, ⟨0, 6⟩, ⟨7, 13⟩, some ⟨⟨14, 20⟩, "r#\"C\"#"⟩, ⟨21, 22⟩, ⟨47, 48⟩,
    [⟨⟨34, 46⟩, [], some (.safe ⟨34, 38⟩),
      .function ⟨⟨39, 41⟩, ⟨⟨42, 43⟩, "f", false⟩, ⟨43, 44⟩, ⟨44, 45⟩, [], none⟩, ⟨45, 46⟩,
      some (.restricted ⟨23, 26⟩ ⟨26, 27⟩ .crate ⟨27, 32⟩ ⟨32, 33⟩)⟩]⟩

private def correspondenceRest : List TokenTree := [.leaf ⟨49, 50⟩ (.word "z")]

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

private def publicFnTokens : List TokenTree :=
  [.leaf ⟨20, 22⟩ (.word "fn"), .leaf ⟨23, 24⟩ (.word "f"),
    .group .paren ⟨24, 25⟩ ⟨25, 26⟩ [], .leaf ⟨26, 27⟩ (.punct ';' .alone)]

private def publicFn : AssociatedFn :=
  ⟨⟨20, 27⟩, ⟨⟨20, 22⟩, ⟨⟨23, 24⟩, "f", false⟩, ⟨24, 25⟩, ⟨25, 26⟩, [], none⟩,
    .declaration ⟨26, 27⟩⟩

example (eofByte : Nat) (rest : List TokenTree) :
    parseExternBlockPrefix eofByte
      (.leaf ⟨0, 6⟩ (.word "unsafe") :: .leaf ⟨7, 13⟩ (.word "extern") ::
        .group .brace ⟨14, 15⟩ ⟨28, 29⟩ (.leaf ⟨16, 19⟩ (.word "pub") :: publicFnTokens) :: rest) =
      .ok (⟨⟨0, 29⟩, ⟨0, 6⟩, ⟨7, 13⟩, none, ⟨14, 15⟩, ⟨28, 29⟩,
        [⟨publicFn.span, [], none, .function publicFn.header, ⟨26, 27⟩, some (.pub ⟨16, 19⟩)⟩]⟩, rest) := by
  have visibility : VisibilityPrefix (.leaf ⟨16, 19⟩ (.word "pub") :: publicFnTokens)
      (some (.pub ⟨16, 19⟩)) publicFnTokens := .bare (by intro _ _ _ _ h; cases h)
  have declaration : ForeignDeclarationPrefix productionForeignMemberGrammar 28 publicFnTokens
      (.function publicFn.header) ⟨26, 27⟩ [] :=
    .function (fn := publicFn) (by cbv) rfl (by simp [publicFn])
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
