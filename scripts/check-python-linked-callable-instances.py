# SPDX-License-Identifier: MIT
"""Check stock instance call slots and the pinned nesting-through-class fixture."""

import argparse
import builtins
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


CLASSES = runpy.run_path(str(Path(__file__).with_name("check-python-linked-classes.py")))
STOCK = CLASSES["STOCK"]
PIN = "tests/python/programs/original/lambda-py/python-reference/scope/nesting-through-class.py"
SHA = "247bb5ef4dbc15d2f0ee7b5bdd55d09baa8ab48266ac4b8d5c093a0c5cfc4613"
LEAN = CLASSES["LEAN"] + """
private def callResults (events : List Core.Closure.Executor.Event) :
    List (Option (Except Core.Closure.RuntimeError Value)) :=
  (events.zip events.tail).filterMap fun (enter, next) =>
    match enter with
    | .enter (.function _) =>
      some (match next with
        | .resume result => some (result.map Seeded.seededValue)
        | _ => none)
    | _ => none

private def callablePin (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let verify (placement : Seeded.SeedPlacement) : Bool := Id.run do
    let space := Seeded.linkedClassSeed (Seeded.legacySeed placement) (Core.Text.ofString "checked_classes")
    let (events, state) := runPrefix compiled.table 512
      (.ready (Seeded.callbackSession space startingHeap) compiled.instructions)
    let .finished ordinary .normal := state | return false
    let seeded := Seeded.run space compiled startingHeap
    let inc : Core.Closure.LinkedInstance := ⟨⟨3⟩, ⟨2⟩⟩
    let plus10 : Core.Closure.LinkedInstance := ⟨⟨7⟩, ⟨6⟩⟩
    let .ok incMethod := Core.Closure.Class.instanceCall seeded.heap inc | return false
    let .ok plus10Method := Core.Closure.Class.instanceCall seeded.heap plus10 | return false
    let expected : List (String × Result) := [
      ("make_adder5", .ok (.linkedInstance inc)), ("make_adder5", .ok (.linkedInstance plus10)),
      ("inc", .ok (.int 2)), ("___assertEqual", .ok .none),
      ("plus10", .ok (.int 8)), ("___assertEqual", .ok .none)]
    return seeded.completion == .ok () && seeded.heap.next == 9 && ordinary.heap.next == 9 &&
      heapView seeded.heap == heapView ordinary.heap &&
      incMethod.code == plus10Method.code && incMethod.captures.toList == [⟨1⟩] &&
      plus10Method.captures.toList == [⟨5⟩] &&
      (seeded.heap.contents 1).map Seeded.seededValue == some (.int 1) && (seeded.heap.contents 5).map Seeded.seededValue == some (.int 10) &&
      (seeded.heap.contents 4).map Seeded.seededValue == some (.dictionaryData []) &&
      (seeded.heap.contents 8).map Seeded.seededValue == some (.dictionaryData []) &&
      classView seeded.heap == [(2, "Adder", none, []), (6, "Adder", none, [])] &&
      seeded.residual.lookupGlobal "inc" == some (.linkedInstance inc) &&
      seeded.residual.lookupGlobal "plus10" == some (.linkedInstance plus10) &&
      (ordinary.globals "inc").map Seeded.seededValue == some (.linkedInstance inc) &&
      (ordinary.globals "plus10").map Seeded.seededValue == some (.linkedInstance plus10) &&
      seeded.residual.builtins == space.builtins &&
      seeded.calls.all (·.observation.caught.isNone) &&
      seeded.calls.map (fun call => (call.callee, call.observation.result)) == expected &&
      callResults events == [some (.ok (.linkedInstance inc)), some (.ok (.linkedInstance plus10)),
        some (.ok (.int 2)), some (.ok (.int 8))]
  let (_, state) := runPrefix compiled.table 512 (.ready (seed .empty) compiled.instructions)
  let .finished fixed (.raised .missingBuildClass) := state | return false
  let fixedSeeded := [Namespace.empty, Seeded.legacySeed .builtin, Seeded.legacySeed .preamble]
  return verify .builtin && verify .preamble && heapView fixed.heap == [some (.int 1)] &&
    (fixed.globals "inc").isNone && fixedSeeded.all fun space =>
      let result := Seeded.run space compiled
      let error := Core.Closure.RuntimeError.missingBuildClass
      result.completion == .error (.raised (.runtime error)) &&
      heapView result.heap == [some (.int 1)] && (result.residual.lookupGlobal "inc").isNone &&
      result.residual.builtins == space.builtins &&
      result.calls.map (fun call => (call.callee, call.observation.result, call.observation.caught)) ==
        [("make_adder5", .error (.raised (.runtime error)), none)]

private def moduleAlias (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let verify (placement : Seeded.SeedPlacement) : Bool := Id.run do
    let space := Seeded.linkedClassSeed (Seeded.stockObjectSeed (Seeded.legacySeed placement))
      (Core.Text.ofString "checked_classes")
    let (events, state) := runPrefix compiled.table 512
      (.ready (Seeded.callbackSession space startingHeap) compiled.instructions)
    let .finished ordinary .normal := state | return false
    let seeded := Seeded.run space compiled startingHeap
    let made : Core.Closure.LinkedInstance := ⟨⟨2⟩, ⟨1⟩⟩
    return seeded.completion == .ok () && seeded.heap.next == 5 && ordinary.heap.next == 5 &&
      heapView seeded.heap == heapView ordinary.heap &&
      (seeded.heap.contents 4).map Seeded.seededValue == some (.stockObject ⟨4⟩) &&
      (ordinary.globals "alias").map Seeded.seededValue == some (.linkedInstance made) &&
      seeded.residual.lookupGlobal "alias" == some (.linkedInstance made) &&
      (ordinary.globals "answer").map Seeded.seededValue == some (.int 9) && seeded.residual.lookupGlobal "answer" == some (.int 9) &&
      callResults events == [some (.ok (.linkedInstance made)), some (.ok (.int 9))] &&
      seeded.calls.map (fun call => (call.callee, call.observation.result)) ==
        [("make", .ok (.linkedInstance made)), ("object", .ok (.stockObject ⟨4⟩)), ("alias", .ok (.int 9))]
  return verify .builtin && verify .preamble
"""


def pin_case(upstream, placements):
    raw = STOCK["SUITE"]["pinned_source"](upstream, PIN, SHA)
    for helpers, preamble in placements:
        helper = helpers["___assertEqual"]
        namespace = {"__name__": "checked_classes", "__builtins__": {"__build_class__": builtins.__build_class__}}
        (namespace if preamble else namespace["__builtins__"])["___assertEqual"] = helper
        pairs, calls = [], []

        def trace(frame, event, _):
            if event == "call":
                if frame.f_code is helper.__code__:
                    pairs.append(tuple(frame.f_locals[name] for name in ("self", "other")))
                elif frame.f_code.co_filename == PIN and frame.f_code.co_name == "__call__":
                    calls.append(dict(frame.f_locals))
            return trace

        saved_trace = sys.gettrace()
        sys.settrace(trace)
        try:
            exec(compile(raw, PIN, "exec", dont_inherit=True, optimize=0), namespace)
        finally:
            sys.settrace(saved_trace)
        inc, plus10 = namespace["inc"], namespace["plus10"]
        assert inc is not plus10 and type(inc) is not type(plus10)
        first, second = type(inc).__call__, type(plus10).__call__
        assert first.__code__ is second.__code__ and first.__code__.co_freevars == ("x",)
        assert first.__closure__[0] is not second.__closure__[0]
        assert first.__closure__[0].cell_contents == 1 and second.__closure__[0].cell_contents == 10
        assert calls == [{"self": inc, "y": 1, "x": 1}, {"self": plus10, "y": -2, "x": 10}]
        assert pairs == [(2, 2), (8, 8)]
    for helpers, preamble in [(None, False), *placements]:
        namespace = {"__builtins__": {}}
        if helpers:
            (namespace if preamble else namespace["__builtins__"]).update(helpers)
        try:
            exec(compile(raw, PIN, "exec", dont_inherit=True, optimize=0), namespace)
        except NameError as error:
            assert str(error) == "__build_class__ not found" and "inc" not in namespace
        else:
            raise AssertionError("missing class builder did not stop the factory")
    return raw, "#guard callablePin pythonSource"


def controls(placements):
    run_python = CLASSES["run_python"]
    control_source = CLASSES["control_source"]
    entries = CLASSES["dictionary_entries"]
    source = control_source("""
        captured = 4
        class Parent:
            captured = 50
            def __call__(receiver, y):
                receiver.last = y
                return captured + y
        class Child(Parent):
            def __init__(receiver, y):
                receiver.first = y
        captured = 7
        made = Child(11)
        alias = made
        dictionary = alias.__dict__
        dictionary["__call__"] = 88
        result = alias(5)
        ___assertEqual(result, 12)
        """)
    for helpers, preamble in placements:
        outcome, scope, bodies, calls, count, reached = run_python(source, helpers, preamble)
        local = reached[0]
        assert outcome is None and scope["tail"] == 9 and calls == [(12, 12)] and count == 0
        assert local["made"] is local["alias"] and type(local["made"]) is local["Child"]
        assert bodies[0][1]["captured"] == 50 and local["Parent"].__call__.__closure__[0].cell_contents == 7
        assert local["made"].__dict__ is local["dictionary"] and local["dictionary"] == {
            "first": 11, "__call__": 88, "last": 5}
    yield source, f"""#guard classRun pythonSource "exercise" "stock" true .normal (.ok .none)
  6 [(2, "Parent", none, [("captured", .int 50)]), (3, "Child", some 2, [])]
  [(1, .int 7), (4, .linkedInstanceData ⟨⟨4⟩, ⟨3⟩⟩ (some ⟨5⟩)),
   (5, .dictionaryData {entries({"first": 11, "__call__": 88, "last": 5})})]
  [] [] (some [some (.ok .none)])"""

    source = """def make():
    class C:
        def __call__(self, ignored):
            return 9
    constructor = C
    instance = constructor()
    kept = instance
    return kept

made = make()
alias = made
answer = alias(object())
"""
    for helpers, preamble in placements:
        outcome, scope, _, _, count, _ = run_python(source, helpers, preamble)
        assert outcome is None and count == 1 and scope["made"] is scope["alias"] and scope["answer"] == 9
    yield source, "#guard moduleAlias pythonSource"

    method = "def __call__(receiver, first, second):\n        receiver.reached = 19\n        return failure"
    cases = (
        ("pass", "x(missing, object())", "NameError", "name 'missing' is not defined",
         '.nameError "missing"', 0, False),
        ("pass", "x(object(), missing)", "NameError", "name 'missing' is not defined",
         '.nameError "missing"', 1, False),
        ("pass", "x(object())", "TypeError", "'C' object is not callable",
         'Core.Closure.Class.typeError "\'C\' object is not callable"', 1, False),
        (method, "x(object())", "TypeError",
         "exercise.<locals>.C.__call__() missing 1 required positional argument: 'second'",
         ".positionalArity 3 2", 1, False),
        (method, "x(object(), 2)", "NameError", "name 'failure' is not defined",
         '.nameError "failure"', 1, True),
    )
    for body, expression, exc, message, error, count, entered in cases:
        source = control_source(f"""class C:
    {body}
x = C()
dictionary = x.__dict__
dictionary["__call__"] = 80
result = 17
result = {expression}
""")
        values = {"__call__": 80}
        if entered:
            values["reached"] = 19
        for helpers, preamble in placements:
            outcome, scope, _, calls, allocations, reached = run_python(source, helpers, preamble)
            assert outcome == (exc, message), (expression, outcome)
            assert "tail" not in scope and not calls and allocations == count
            assert reached[0]["x"].__dict__ == values and reached[0]["result"] == 17
        allocated = ", (4, .stockObject ⟨4⟩)" if count else ""
        yield source, f"""#guard classRun pythonSource "exercise" "stock" true
  (.raised ({error})) (.error (.raised (.runtime ({error})))) {4 + count}
  [(1, "C", none, [])] [(2, .linkedInstanceData ⟨⟨2⟩, ⟨1⟩⟩ (some ⟨3⟩)),
   (3, .dictionaryData {entries(values)}){allocated}] [] [] (some [])"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    assert subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"],
                                   text=True).strip() == STOCK["SUITE"]["UPSTREAM_REVISION"]
    basis, preamble = STOCK["PRIOR"]["pinned_helpers"](args.upstream, ("___assertTrue", "___assertFalse"))
    placements = ((basis, False), (preamble, True))
    pin = pin_case(args.upstream, placements)
    cases = list(controls(placements))
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"), [pin, *cases], LEAN,
                                            extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "pin_sha256": SHA, "pin_admitted": True,
                      "supplemental_placements_completed": ["builtin", "preamble"],
                      "assertion_pairs": [[2, 2], [8, 8]], "controls": len(cases),
                      "fixed_profiles_error": "NameError: __build_class__ not found"}))


if __name__ == "__main__":
    main()
