module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex

/-! # Source regressions for Rust 2024 qualified paths -/

namespace Silmaril.Languages.Rust.Frontend

private def identAt (start stop : Nat) (text : String) : Ident :=
  ⟨⟨start, stop⟩, text, false⟩

private def tyAt (start stop : Nat) (text : String) : Ty :=
  .path ⟨start, stop⟩ (identAt start stop text) []

private def segmentAt (start stop : Nat) (text : String) : PathSegment Ty PathName :=
  ⟨.ident (identAt start stop text), none⟩

private def typePrefix (source : String) : Except Diagnostic (Ty × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseTyPrefix stream.eofByte stream.trees

private def qualifiedPrefix (context : Grammar.PathContext) (source : String) :
    Except Diagnostic (QualifiedPath Ty × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseQualifiedPathPrefix context stream.eofByte stream.trees

private def withoutTrait : QualifiedPath Ty :=
  ⟨⟨0, 9⟩, ⟨0, 1⟩, tyAt 1 2 "T", none, ⟨2, 3⟩, ⟨⟨3, 5⟩, segmentAt 5 9 "Item"⟩, []⟩

example : parseExpr "<T>::Item" = .ok (.qualifiedPath withoutTrait) := by cbv
example : typePrefix "<T>::Item" = .ok (.qualifiedPath withoutTrait, []) := by cbv

-- The two generic closers and the qualification closer are adjacent.
example : parseExpr "/*é*/ <(T, [*mut U; 1]) as ::a::Tr<V<W>>>::r#type::<Z,>::m()" =
    .ok (.call ⟨7, 61⟩ (.qualifiedPath
      ⟨⟨7, 59⟩, ⟨7, 8⟩,
        .tuple ⟨8, 24⟩ ⟨8, 9⟩
          [tyAt 9 10 "T", .array ⟨12, 23⟩ ⟨12, 13⟩
            (.rawPtr ⟨13, 19⟩ ⟨13, 14⟩ ⟨14, 17⟩ .mutable (tyAt 18 19 "U"))
            ⟨19, 20⟩ ⟨21, 22⟩ "1" ⟨22, 23⟩]
          [⟨10, 11⟩] ⟨23, 24⟩,
        some (⟨25, 27⟩, ⟨⟨28, 41⟩, some ⟨28, 30⟩, segmentAt 30 31 "a",
          [⟨⟨31, 33⟩, ⟨.ident (identAt 33 35 "Tr"), some ⟨none, ⟨35, 36⟩,
            [.path ⟨36, 40⟩ (identAt 36 37 "V") [tyAt 38 39 "W"]], [], ⟨40, 41⟩⟩⟩⟩]⟩),
        ⟨41, 42⟩, ⟨⟨42, 44⟩, ⟨.ident ⟨⟨44, 50⟩, "type", true⟩,
          some ⟨some ⟨50, 52⟩, ⟨52, 53⟩, [tyAt 53 54 "Z"], [⟨54, 55⟩], ⟨55, 56⟩⟩⟩⟩,
        [⟨⟨56, 58⟩, segmentAt 58 59 "m"⟩]⟩) []) := by cbv

-- A qualified type can be the self type or an angle argument of another path.
example : typePrefix "<<T>::A as Tr>::Item<<U>::B,>::End::<V>,Next" =
    .ok (.qualifiedPath
      ⟨⟨0, 39⟩, ⟨0, 1⟩,
        .qualifiedPath ⟨⟨1, 7⟩, ⟨1, 2⟩, tyAt 2 3 "T", none, ⟨3, 4⟩,
          ⟨⟨4, 6⟩, segmentAt 6 7 "A"⟩, []⟩,
        some (⟨8, 10⟩, ⟨⟨11, 13⟩, none, segmentAt 11 13 "Tr", []⟩),
        ⟨13, 14⟩, ⟨⟨14, 16⟩, ⟨.ident (identAt 16 20 "Item"),
          some ⟨none, ⟨20, 21⟩,
            [.qualifiedPath ⟨⟨21, 27⟩, ⟨21, 22⟩, tyAt 22 23 "U", none, ⟨23, 24⟩,
              ⟨⟨24, 26⟩, segmentAt 26 27 "B"⟩, []⟩], [⟨27, 28⟩], ⟨28, 29⟩⟩⟩⟩,
        [⟨⟨29, 31⟩, ⟨.ident (identAt 31 34 "End"),
          some ⟨some ⟨34, 36⟩, ⟨36, 37⟩, [tyAt 37 38 "V"], [], ⟨38, 39⟩⟩⟩⟩]⟩,
      [.leaf ⟨39, 40⟩ (.punct ',' .alone), .leaf ⟨40, 44⟩ (.word "Next")]) := by cbv

example : qualifiedPrefix .expr "<T as Tr<U>>::Item::<V>(x),Next" =
    .ok (⟨⟨0, 23⟩, ⟨0, 1⟩, tyAt 1 2 "T",
      some (⟨3, 5⟩, ⟨⟨6, 11⟩, none, ⟨.ident (identAt 6 8 "Tr"),
        some ⟨none, ⟨8, 9⟩, [tyAt 9 10 "U"], [], ⟨10, 11⟩⟩⟩, []⟩),
      ⟨11, 12⟩, ⟨⟨12, 14⟩, ⟨.ident (identAt 14 18 "Item"),
        some ⟨some ⟨18, 20⟩, ⟨20, 21⟩, [tyAt 21 22 "V"], [], ⟨22, 23⟩⟩⟩⟩, []⟩,
      [.group .paren ⟨23, 24⟩ ⟨25, 26⟩ [.leaf ⟨24, 25⟩ (.word "x")],
        .leaf ⟨26, 27⟩ (.punct ',' .alone), .leaf ⟨27, 31⟩ (.word "Next")]) := by cbv

example : (parseFile ("fn f(x: <T>::Item) -> <U as Tr>::A " ++
    "{ let y: <T>::B = <U>::make(); <T>::done } fn g() {}")).map (fun file =>
      match file.items with
      | [⟨_, _, [], [⟨_, _, .qualifiedPath input⟩], some (.qualifiedPath output),
            .mk _ [.letBind _ _ (some (.qualifiedPath localTy)) (.call _ (.qualifiedPath callee) [])]
              (some (.qualifiedPath tail))⟩, next] =>
        ([input.span, output.span, localTy.span, callee.span, tail.span, next.span], next.name.text)
      | _ => ([], "")) =
    .ok ([⟨8, 17⟩, ⟨22, 34⟩, ⟨44, 50⟩, ⟨53, 62⟩, ⟨66, 75⟩, ⟨78, 87⟩], "g") := by cbv

private def issue {α : Type} : Except Diagnostic α → Option (Phase × ErrorCode × Span)
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span)

example : issue (typePrefix "<as Tr>::Item") = some (.parse, .expected, ⟨1, 3⟩) := by cbv
example : issue (typePrefix "<T r#as Tr>::Item") = some (.parse, .expected, ⟨3, 7⟩) := by cbv
example : issue (parseExpr "<T as>::Item") = some (.parse, .expected, ⟨5, 6⟩) := by cbv
example : issue (typePrefix "<T as Tr::>::Item") = some (.parse, .expected, ⟨10, 11⟩) := by cbv
example : issue (parseExpr "<T as Tr") = some (.parse, .expected, ⟨8, 8⟩) := by cbv
example : issue (typePrefix "<T as Tr<U>::Item") = some (.parse, .expected, ⟨17, 17⟩) := by cbv
example : issue (parseExpr "<T>Item") = some (.parse, .expected, ⟨3, 7⟩) := by cbv
example : issue (typePrefix "<T>: :Item") = some (.parse, .expected, ⟨3, 4⟩) := by cbv
example : issue (parseExpr "<T>:/****/:Item") = some (.parse, .expected, ⟨3, 4⟩) := by cbv
example : issue (typePrefix "<T>::::Item") = some (.parse, .expected, ⟨5, 6⟩) := by cbv
example : issue (parseExpr "<T>") = some (.parse, .expected, ⟨3, 3⟩) := by cbv
example : issue (typePrefix "<T>::") = some (.parse, .expected, ⟨5, 5⟩) := by cbv
example : issue (parseExpr "<T>::Item::") = some (.parse, .expected, ⟨11, 11⟩) := by cbv
example : issue (parseExpr "<T>::Item : : tail") = some (.parse, .trailingInput, ⟨10, 11⟩) := by cbv
example : issue (parseExpr "<T>::Item<U>") = some (.parse, .trailingInput, ⟨9, 10⟩) := by cbv
example : issue (parseExpr "call(<T>::A <U as Tr>::B())") = some (.parse, .expected, ⟨12, 13⟩) := by cbv
example : issue (parseFile "fn f(x: <T>::A y: <U>::B) {}") = some (.parse, .expected, ⟨15, 16⟩) := by cbv

example : issue (parseExpr "<T>::$crate::Item") = some (.parse, .unsupported, ⟨5, 11⟩) := by cbv
example : issue (typePrefix "<T as Tr(U)>::Item") = some (.parse, .unsupported, ⟨8, 11⟩) := by cbv
example : issue (parseExpr "<T>::Item::<'a>") = some (.parse, .unsupported, ⟨12, 13⟩) := by cbv
example : issue (typePrefix "<T as Tr<1>>::Item") = some (.parse, .unsupported, ⟨9, 10⟩) := by cbv

end Silmaril.Languages.Rust.Frontend
