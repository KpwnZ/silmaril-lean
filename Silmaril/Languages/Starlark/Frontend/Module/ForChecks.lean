module

import Silmaril.Languages.Starlark.Frontend.Module.Thms
public import Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Defs
import all Silmaril.Languages.Starlark.Frontend.Defs
import all Silmaril.Languages.Starlark.Frontend.Lexer.Defs
import all Silmaril.Languages.Starlark.Modules.Resolve.Defs
import all Silmaril.Languages.Starlark.Functions.Lowering.Resolve.Defs
import all Silmaril.Languages.Starlark.Functions.Denotation.Defs
meta import Lean.Elab.Tactic.Cbv
meta import Silmaril.Languages.Starlark.Frontend.Defs
meta import Silmaril.Languages.Starlark.Modules.Resolve.Defs
meta import Silmaril.Languages.Starlark.Modules.Defs
meta import Silmaril.Languages.Starlark.Functions.Denotation.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

private def listLoop :=
  "def f():\n  for x in [9, 2, 7]:\n    seen=[x]\n  return x\nout=f()"

private def tupleLoop :=
  "def f():\n  for x in (9, 2, 7):\n    seen=[x]\n  return x\nout=f()"

private def dictLoop :=
  "def f():\n  for key in {'z':1, 'aa':2}:\n    last=key\n  return len(last)\nout=f()"

private def rangeLoop :=
  "def f():\n  for x in range(2, 9, 3):\n    seen=[x]\n  return x\nout=f()"

private def emptyLoop :=
  "def f(x):\n  for x in []:\n    pass\n  return x\nout=f(99)"

private def emptyLocal :=
  "def f():\n  for x in []:\n    pass\n  return x\nout=f()"

private def shadowedIterable :=
  "x=[7]\ndef f():\n  for x in x:\n    pass\n  return x\nout=f()"

private def nestedLoop :=
  "def f():\n  for x in [4, 8]:\n    for y in (0, 5, 6):\n      if y:\n        break\n" ++
  "      continue\n      len(9)\n  return x\nout=f()"

private def breakLoop :=
  "def f():\n  for x in [9, 2, 7]:\n    break\n    len(9)\n  return x\nout=f()"

private def returningLoop :=
  "# 雪\r\ndef f():\r\n  for item in range(3):\r\n    return item\r\n  return len(9)\r\nout=f()\r\n"

private def failedBody :=
  "def f():\n  for x in [5, 7]:\n    seen=[x]\n    len(x)\n  return 99\nout=f()"

private def failedIterable :=
  "def f():\n  for x in len([70]):\n    pass\n  return 99\nout=f()"

public def forControls : List Control := [
  ⟨"for-list-order", listLoop, .exportedInt 7⟩,
  ⟨"for-tuple-order", tupleLoop, .exportedInt 7⟩,
  ⟨"for-dictionary-key-order", dictLoop, .exportedInt 2⟩,
  ⟨"for-lazy-range-order", rangeLoop, .exportedInt 8⟩,
  ⟨"for-empty-preserves-parameter", emptyLoop, .exportedInt 99⟩,
  ⟨"for-empty-leaves-local-uninitialized", emptyLocal, .uninitializedLocal "x"⟩,
  ⟨"for-target-shadows-iterable-read", shadowedIterable, .uninitializedLocal "x"⟩,
  ⟨"for-continue-and-inner-break", nestedLoop, .exportedInt 8⟩,
  ⟨"for-break-skips-tail", breakLoop, .exportedInt 9⟩,
  ⟨"for-return-skips-iterations-and-suffix", returningLoop, .exportedInt 0⟩,
  ⟨"for-reached-suite-error", failedBody, .integerHasNoLength⟩,
  ⟨"for-reached-noniterable", failedIterable, .notIterable⟩,
  ⟨"for-reject-break-outside-loop", "def f():\n  if 0:\n    break\n  return 1", .loopControlOutside "break"⟩,
  ⟨"for-reject-continue-outside-loop", "def f():\n  continue\n  return 1", .loopControlOutside "continue"⟩]

#guard forControls.all fun control => decide (observe control.source = some control.expected)

private def headerSpans : Option (String × Span × Span) := do
  let .ok [definition, _] := parseFileUtf8 returningLoop.toUTF8 | none
  let .define fn := definition.command | none
  let first :: _ := fn.body | none
  let .forIn target span iterable _ := first.stmt | none
  return (target, span, iterable.span)

example : headerSpans = some
    ("item", ⟨⟨23, 3, 7⟩, ⟨27, 3, 11⟩⟩, ⟨⟨31, 3, 15⟩, ⟨39, 3, 23⟩⟩) := by decide +kernel

private def normalizedLoop : Bool :=
  match parseUtf8 returningLoop.toUTF8 with
  | .ok parsed =>
    match parsed.toCommands with
    | [.define "f" _ (.seq (.forIn "item" (.call (.scalar (.read "range")) [.scalar (.int 3)] [] none none)
        (.ret (some (.scalar (.read "item"))))) (.ret _)), .assign "out" _] => true
    | _ => false
  | .error _ => false

example : normalizedLoop = true := by decide +kernel

private def int (n : Int) : Lists.Value := .scalar (.int n)

private def activeCaller : Lists.State :=
  { heap := #[⟨.list [int 63], false⟩], iterators := [0] }

-- Execute the resolved body directly, before any call or module restoration.
private def runBody (text : String) : Option (Lists.Outcome Lists.Iteration.Flow) := do
  let parsed ← (parseUtf8 text.toUTF8).toOption
  let resolved ← (Modules.Resolve.resolve parsed.toCommands).toOption
  let declaration ← resolved.program[0]?
  let initial := Functions.activate activeCaller declaration [] []
  return Functions.run resolved.program declaration.body initial

private def seen (state : Lists.State) : List Int :=
  state.heap.toList.filterMap fun cell => match cell.contents with
    | .list [.scalar (.int value)] => some value
    | _ => none

private def observesOrder (text : String) (value : Int) (order : List Int) : Bool :=
  match runBody text with
  | some (.ok (.returned result) final) =>
    result == int value && final.iterators == activeCaller.iterators && seen final == 63 :: order
  | _ => false

#guard observesOrder listLoop 7 [9, 2, 7] && observesOrder tupleLoop 7 [9, 2, 7] &&
  observesOrder rangeLoop 8 [2, 5, 8] && observesOrder returningLoop 0 [] &&
  observesOrder breakLoop 9 [] && observesOrder nestedLoop 8 []

#guard match runBody failedBody, runBody failedIterable with
  | some (.error (.builtinType .len (.scalar (.int 5))) body),
      some (.error .notIterable operand) =>
    body.iterators == activeCaller.iterators && operand.iterators == activeCaller.iterators &&
      seen body == [63, 5] && seen operand == [63, 70] &&
      body.heap[3]? == some ⟨.list [int 5, int 7], false⟩
  | _, _ => false

#guard match parseUtf8 "for x in [1]:\n  pass".toUTF8,
    parseUtf8 "def f():\n  for (x, y) in [(1, 2)]:\n    pass".toUTF8,
    parseUtf8 "def f():\n  for x in [1]: pass".toUTF8 with
  | .error ⟨.unsupported .compoundStatement, _⟩, .error ⟨.expected "a loop target name", _⟩,
      .error ⟨.unsupported .inlineSuite, _⟩ => true
  | _, _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
