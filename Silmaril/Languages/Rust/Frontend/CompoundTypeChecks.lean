module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import Silmaril.Languages.Rust.Frontend.Defs
import Silmaril.Languages.Rust.Frontend.Items
meta import Silmaril.Languages.Rust.Frontend.Defs
meta import Silmaril.Languages.Rust.Frontend.Items

/-! # Source regressions for Rust 2024 compound types -/

namespace Silmaril.Languages.Rust.Frontend

private def typePrefix (source : String) : Except Diagnostic (Ty × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseTyPrefix stream.eofByte stream.trees

private def path (start stop : Nat) (text : String) : Ty :=
  .path ⟨start, stop⟩ ⟨⟨start, stop⟩, text, false⟩ []

example : typePrefix "() (T)" =
    .ok (.unit ⟨0, 2⟩, [.group .paren ⟨3, 4⟩ ⟨5, 6⟩ [.leaf ⟨4, 5⟩ (.word "T")]]) := by cbv

example : typePrefix "&mut A<B>, next" =
    .ok (.ref ⟨0, 9⟩ none .mutable
      (.path ⟨5, 9⟩ ⟨⟨5, 6⟩, "A", false⟩ [path 7 8 "B"]),
      [.leaf ⟨9, 10⟩ (.punct ',' .alone), .leaf ⟨11, 15⟩ (.word "next")]) := by cbv

example : typePrefix "(T) (U)" =
    .ok (.paren ⟨0, 3⟩ ⟨0, 1⟩ (path 1 2 "T") ⟨2, 3⟩,
      [.group .paren ⟨4, 5⟩ ⟨6, 7⟩ [.leaf ⟨5, 6⟩ (.word "U")]]) := by cbv

example : typePrefix "(T,), next" =
    .ok (.tuple ⟨0, 4⟩ ⟨0, 1⟩ [path 1 2 "T"] [⟨2, 3⟩] ⟨3, 4⟩,
      [.leaf ⟨4, 5⟩ (.punct ',' .alone), .leaf ⟨6, 10⟩ (.word "next")]) := by cbv

example : typePrefix "(T,U)" =
    .ok (.tuple ⟨0, 5⟩ ⟨0, 1⟩ [path 1 2 "T", path 3 4 "U"] [⟨2, 3⟩] ⟨4, 5⟩, []) := by cbv

example : typePrefix "[T; 0] [U]" =
    .ok (.array ⟨0, 6⟩ ⟨0, 1⟩ (path 1 2 "T") ⟨2, 3⟩ ⟨4, 5⟩ "0" ⟨5, 6⟩,
      [.group .bracket ⟨7, 8⟩ ⟨9, 10⟩ [.leaf ⟨8, 9⟩ (.word "U")]]) := by cbv

example : typePrefix "*mut T,;" =
    .ok (.rawPtr ⟨0, 6⟩ ⟨0, 1⟩ ⟨1, 4⟩ .mutable (path 5 6 "T"),
      [.leaf ⟨6, 7⟩ (.punct ',' .joint), .leaf ⟨7, 8⟩ (.punct ';' .alone)]) := by cbv

example : typePrefix "/*é*/ &mut (*const [TT; 1_0], *mut [()],); next!{}" =
    .ok (.ref ⟨7, 42⟩ none .mutable (.tuple ⟨12, 42⟩ ⟨12, 13⟩
      [.rawPtr ⟨13, 29⟩ ⟨13, 14⟩ ⟨14, 19⟩ .immutable
        (.array ⟨20, 29⟩ ⟨20, 21⟩ (path 21 23 "TT") ⟨23, 24⟩ ⟨25, 28⟩ "1_0" ⟨28, 29⟩),
       .rawPtr ⟨31, 40⟩ ⟨31, 32⟩ ⟨32, 35⟩ .mutable
        (.slice ⟨36, 40⟩ ⟨36, 37⟩ (.unit ⟨37, 39⟩) ⟨39, 40⟩)]
      [⟨29, 30⟩, ⟨40, 41⟩] ⟨41, 42⟩),
      [.leaf ⟨42, 43⟩ (.punct ';' .alone), .leaf ⟨44, 48⟩ (.word "next"),
        .leaf ⟨48, 49⟩ (.punct '!' .alone), .group .brace ⟨49, 50⟩ ⟨50, 51⟩ []]) := by cbv

#guard match parseFile "fn f(x: &'a (T), y: Box<Box<*mut [T; 0]>>) -> (T, [U],) {}" with
  | .ok ⟨_, [⟨_, _, [],
      [⟨_, _, .ref _ (some lifetime) .immutable (.paren ..)⟩,
       ⟨_, _, .path _ box [.path _ inner [.rawPtr _ _ _ .mutable (.array _ _ _ _ _ "0" _)]]⟩],
      some (.tuple _ _ [.path .., .slice ..] [_, _] _), _⟩]⟩ =>
    lifetime.text == "a" && box.text == "Box" && inner.text == "Box"
  | _ => false

#guard match parseItemFile
    "struct S { x: &(A, [B]), y: *const (T) } trait Tr { fn f(x: [T; 0]) -> *mut T; }" with
  | .ok ⟨_, _, [⟨_, .structItem ⟨_, _, _, .named _ _
      [⟨_, ⟨_, _, _, .ref _ none .immutable (.tuple ..), some _⟩⟩,
       ⟨_, ⟨_, _, _, .rawPtr _ _ _ .immutable (.paren ..), none⟩⟩]⟩⟩,
      ⟨_, .traitItem ⟨_, _, _, ⟨_, _, [],
        [⟨_, ⟨_, header, .declaration _⟩⟩]⟩⟩⟩]⟩ =>
    match header.params, header.returnType with
    | [⟨_, _, .array ..⟩], some (_, .rawPtr _ _ _ .mutable _) => true
    | _, _ => false
  | _ => false

#guard match parseItemFile "enum E { V(pub (), pub (T), pub (T,), pub(crate) [T], pub (crate::T)) }" with
  | .ok ⟨_, _, [⟨_, .enumItem ⟨_, _, _, _, _, [⟨_, ⟨_, _, .tuple _ _
      [⟨⟨[], some (.pub _)⟩, ⟨_, .unit _, some _⟩⟩,
       ⟨⟨[], some (.pub _)⟩, ⟨_, .paren .., some _⟩⟩,
       ⟨⟨[], some (.pub _)⟩, ⟨_, .tuple .., some _⟩⟩,
       ⟨⟨[], some (.restricted _ _ .crate _ _)⟩, ⟨_, .slice .., some _⟩⟩,
       ⟨⟨[], some (.pub _)⟩, ⟨_, .paren _ _ (.sourcePath _) _, none⟩⟩], none⟩⟩]⟩⟩]⟩ => true
  | _ => false

private def issue {α : Type} (parsed : Except Diagnostic α) : Option (ErrorCode × Span) :=
  match parsed with
  | .error d => if d.phase == .parse then some (d.code, d.span) else none
  | .ok _ => none

#guard ([("(T U), V", .expected, ⟨3, 4⟩), ("(T,,U); Z", .expected, ⟨3, 4⟩),
    ("[] T", .expected, ⟨1, 1⟩), ("[T 1], U", .expected, ⟨3, 4⟩),
    ("[T;   ] ; 2", .expected, ⟨6, 6⟩), ("[T; N]", .expected, ⟨4, 5⟩),
    ("[T; 0x10]", .expected, ⟨4, 8⟩), ("[T; 1usize]", .expected, ⟨4, 10⟩),
    ("[T; 1.0]", .expected, ⟨4, 7⟩), ("[T; {1}]", .expected, ⟨4, 7⟩),
    ("[T; 1+2], U", .trailingInput, ⟨5, 6⟩), ("[T; 1 2] U", .trailingInput, ⟨6, 7⟩),
    ("* T", .expected, ⟨2, 3⟩), ("* r#const T", .expected, ⟨2, 9⟩),
    ("*mut  /* end */", .expected, ⟨15, 15⟩), ("(*const) T", .expected, ⟨7, 7⟩),
    ("Box<(T,), [U; 1] V>", .expected, ⟨17, 18⟩)] : List (String × ErrorCode × Span)).all
  fun (source, code, span) => issue (typePrefix source) == some (code, span)

#guard issue (parseItemFile "enum E { V(pub(in) (T)) }") == some (.expected, ⟨17, 17⟩)

end Silmaril.Languages.Rust.Frontend
