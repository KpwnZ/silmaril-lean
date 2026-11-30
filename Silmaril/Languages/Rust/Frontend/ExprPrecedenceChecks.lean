module

meta import Lean.Elab.Tactic.Cbv
import all Init.Data.Array.BinSearch
import all Silmaril.Languages.Rust.Frontend.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import Silmaril.Languages.Rust.Grammar.ExprPrecedence.Thms
import all Silmaril.Languages.Rust.Grammar.Range
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid

namespace Silmaril.Languages.Rust.Frontend

open Grammar

#print axioms localLetInitPrefix_of_precedence
#print axioms localLetInitPrefix_iff_precedence
#print axioms parseExprTrees_of_precedence
#print axioms longestDotStopsPrecedence
#print axioms localLetInitPrefix_stopsAtCompoundDot

private def sourcePrefix (source : String) : Except Diagnostic (Expr × List TokenTree) := do
  let stream ← (lex source).bind group
  Parser.localLetInitPrefix 24 stream.eofByte stream.trees

private def p (start : Nat) (ch : Char) (spacing : Spacing := .alone) : TokenTree :=
  .leaf ⟨start, start + 1⟩ (.punct ch spacing)

private def path (start : Nat) (name : String) : Expr :=
  .path ⟨start, start + 1⟩ ⟨⟨start, start + 1⟩, name, false⟩ []

example : sourcePrefix "x..2" = .ok (path 0 "x", [p 1 '.' .joint, p 2 '.', .leaf ⟨3, 4⟩ (.decimal "2")]) :=
  by cbv

example : sourcePrefix "x = &*f(1).g()..=2;" =
    .ok (.assign ⟨0, 14⟩ (path 0 "x")
      (.borrow ⟨4, 14⟩ .immutable (.deref ⟨5, 14⟩
        (.methodCall ⟨6, 14⟩ (.call ⟨6, 10⟩ (path 6 "f") [.natLit ⟨8, 9⟩ "1"])
          ⟨10, 11⟩ ⟨⟨11, 12⟩, "g", false⟩ none ⟨12, 14⟩ []))),
      [p 14 '.' .joint, p 15 '.' .joint, p 16 '=', .leaf ⟨17, 18⟩ (.decimal "2"), p 18 ';']) :=
  by cbv

example : sourcePrefix "x...=2" =
    .ok (path 0 "x", [p 1 '.' .joint, p 2 '.' .joint, p 3 '.' .joint, p 4 '=',
      .leaf ⟨5, 6⟩ (.decimal "2")]) := by cbv

private def openParen : Span := ⟨3, 4⟩
private def closeParen : Span := ⟨4, 5⟩
private def afterCall : List TokenTree :=
  [p 5 '.' .joint, p 6 '.' .joint, p 7 '=', .leaf ⟨8, 9⟩ (.decimal "2"), p 9 ',']
private def afterAtom : List TokenTree := .group .paren openParen closeParen [] :: afterCall
private def input : List TokenTree := p 0 '&' .joint :: p 1 '*' :: .leaf ⟨2, 3⟩ (.word "f") :: afterAtom
private def borrowedCall : Expr :=
  .borrow ⟨0, 5⟩ .immutable (.deref ⟨1, 5⟩ (.call ⟨2, 5⟩ (path 2 "f") []))

private theorem dotsRecognized : parseCompoundPunctuationPrefix afterCall =
    some (⟨.dotDotEq, ⟨5, 6⟩, ⟨7, 8⟩, .alone, some ⟨6, 7⟩⟩,
      [.leaf ⟨8, 9⟩ (.decimal "2"), p 9 ',']) := rfl

private theorem derivation : ScopedExprPrecedence 12 10 input borrowedCall afterCall := by
  have stop := longestDotStopsPrecedence dotsRecognized (Or.inr (Or.inl rfl))
  apply AssignmentSpine.stop _ stop.2
  unfold input borrowedCall
  refine TightExprPrefix.shared (fuel := 10) (amp := ⟨0, 1⟩) (spacing := .joint)
    (expr := .deref ⟨1, 5⟩ (.call ⟨2, 5⟩ (path 2 "f") [])) ?_ ?_
  · simp [SharedBorrowBoundary, p]
  refine TightExprPrefix.deref (fuel := 9) (star := ⟨1, 2⟩) (spacing := .alone)
    (expr := .call ⟨2, 5⟩ (path 2 "f") []) ?_
  refine TightExprPrefix.atomWithSuffix (fuel := 8) (atom := path 2 "f")
    (afterAtom := afterAtom) (by simp [StartsPunct]) (by simp [StartsPunct]) ?_ ?_
  · cbv
  · exact .call (by cbv) (stop.1 _ _)

example : Parser.localLetInitPrefix 12 10 input = .ok (borrowedCall, afterCall) :=
  (localLetInitPrefix_iff_precedence ⟨_, _, derivation⟩).mpr derivation

private def failure (source : String) : Option (ErrorCode × Span × String) :=
  match parseExpr source with
  | .ok _ => none
  | .error e => some (e.code, e.span, e.message)

example : failure "x. .y" = some (.expected, ⟨3, 4⟩, "expected identifier") := by cbv
example : failure "x.field" = some (.expected, ⟨7, 7⟩, "expected method argument group") := by cbv
example : failure "x..=" = some (.trailingInput, ⟨1, 2⟩, "trailing input") := by cbv
example : failure "x...=2" = some (.trailingInput, ⟨1, 2⟩, "trailing input") := by cbv
example : failure "1..2..3" = some (.trailingInput, ⟨1, 2⟩, "trailing input") := by cbv
example : failure "(1..2)..3" = some (.trailingInput, ⟨2, 3⟩, "trailing input") := by cbv
example : failure "&(1..2)" = some (.trailingInput, ⟨3, 4⟩, "trailing input") := by cbv
example : failure "f(1..2)" = some (.expected, ⟨3, 4⟩, "expected ,") := by cbv

example : parseRangeOperatorPrefix 6 [p 1 '.' .joint, p 2 '.' .joint, p 3 '.' .joint, p 4 '=',
      .leaf ⟨5, 6⟩ (.decimal "2")] =
    .error ⟨.parse, .unsupported, ⟨1, 4⟩, none, "ellipsis is outside the range expression grammar"⟩ :=
  rfl

end Silmaril.Languages.Rust.Frontend
