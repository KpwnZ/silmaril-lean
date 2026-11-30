# SPDX-License-Identifier: MIT
"""Compare the checked stock tuple iterator protocol with CPython 3.13.5."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from textwrap import dedent


TRY = runpy.run_path(str(Path(__file__).with_name("check-python-module-try-calls.py")))
STOCK = TRY["STOCK"]
PIN = "tests/python/programs/original/k-python/programs/testtuples6.py"
SHA = "2efc65a0db56688187b36a69a8e4bd3ecf710bf50a5bb217936c0d18a0527acf"

LEAN = TRY["LEAN"] + """
open Core.Closure (RuntimeError)
open Core.Closure.Class (typeError)

private def iteratorSeed (placement : Seeded.SeedPlacement) (pin : Bool) : Namespace :=
  let required : Bindings := [("iter", .builtin (.iterator .iter)), ("TypeError", .exceptionClass .typeError)]
  let bindings := if pin then required else required ++ [
    ("next", .builtin (.iterator .next)), ("object", .stockObjectClass), ("NameError", .exceptionClass .nameError),
    ("StopIteration", .exceptionClass .stopIteration), ("AssertionError", .exceptionClass .assertionError)]
  match placement with
  | .builtin => { builtins := bindings, moduleGlobals := [] }
  | .preamble => { builtins := [], moduleGlobals := bindings }

private def stop : RuntimeError := .raisedInstance (.empty .stopIteration)

private def thrown (error : RuntimeError) : Result := .error (.raised (.runtime error))

private def verifyIteratorIn (spaceFor : Seeded.SeedPlacement → Namespace)
    (source : Source.Module) (completion : Completion)
    (receipts : List (String × Result)) (invocations : Nat) (reached : List Value := [])
    (bound : Bindings := []) (absent : List String := []) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  return [Seeded.SeedPlacement.builtin, .preamble].all fun placement =>
    let space := spaceFor placement
    let initial := State.ready (Seeded.callbackSession space startingHeap) compiled.instructions
    let (_, state) := runPrefix compiled.table 512 initial
    match state with
    | .finished ordinary ordinaryCompletion =>
      let result := Seeded.run space compiled startingHeap
      let expected : Except Seeded.ModuleFailure Unit := match completion with
        | .normal => .ok ()
        | .assertionError => .error (.raised (.assertionError .empty))
        | .raised error => .error (.raised (.runtime error))
        | _ => .error .unsupported
      let heap := some (.int 37 : Value) :: reached.map some
      ordinaryCompletion == completion && result.completion == expected &&
        result.residual.builtins == space.builtins &&
        compareTryInvocations compiled.table rows 512 initial == some invocations &&
        heapView ordinary.heap == heap && heapView result.heap == heap &&
        result.calls.map (fun call => (call.callee, call.observation.result)) == receipts &&
        result.calls.all (·.observation.caught.isNone) &&
        bound.all (fun (name, value) => (ordinary.globals name).map Seeded.seededValue == some value &&
          result.residual.lookupGlobal name == some value) &&
        absent.all (fun name => (ordinary.globals name).isNone && (result.residual.lookupGlobal name).isNone)
    | _ => false

private def verifyIterator (source : Source.Module) (completion : Completion)
    (receipts : List (String × Result)) (invocations : Nat) (reached : List Value := [])
    (bound : Bindings := []) (absent : List String := []) (pin : Bool := false) : Bool :=
  verifyIteratorIn (fun placement => iteratorSeed placement pin) source completion receipts invocations reached bound absent

private def fixedPin (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let some (.scalar (.assertion (.binary .equal (.read "x" _) (.integer 7)))) :=
    compiled.instructions.getLast? | return false
  let (_, state) := runPrefix compiled.table 512 (.ready (seed .empty) compiled.instructions)
  let .finished ordinary (.raised (.nameError "TypeError")) := state | return false
  return ordinary.heap.next == 0 && (ordinary.globals "x").isNone &&
    [Namespace.empty, Seeded.legacySeed .builtin, Seeded.legacySeed .preamble].all fun space =>
      let result := Seeded.run space compiled
      result.completion == .error (.raised (.runtime (.nameError "TypeError"))) &&
      result.heap.next == 0 && (result.residual.lookupGlobal "x").isNone &&
      result.calls.map (fun call => (call.callee, call.observation.result)) == [("iter", thrown (.nameError "iter"))]

open Core.Closure in
#guard Iterator.acquire startingHeap (.tupleIterator ⟨0⟩) == .error .unsupportedPreparedCall
open Core.Closure in
#guard Iterator.advance startingHeap (.tupleIterator ⟨1⟩) == .error .unsupportedPreparedCall
open Core.Closure in
#guard Iterator.acquire startingHeap (.tupleObject ⟨some 0, [.int 7]⟩) == .error .unsupportedPreparedCall
open Core.Closure in
#guard Iterator.prepare startingHeap .iter [.int 1, .int 2] == .error .unsupportedPreparedCall
"""


def execute(source, preamble, *, pin=False):
    bindings = {"iter": iter, "TypeError": TypeError}
    if not pin:
        bindings.update(next=next, object=object, NameError=NameError,
                        StopIteration=StopIteration, AssertionError=AssertionError)
    namespace = {"__builtins__": {}}
    (namespace if preamble else namespace["__builtins__"]).update(bindings)
    filename = "<stock tuple iterator>"
    effects, errors, lines = [], [], []
    watched = {iter: "iter", next: "next", object: "object"}

    def call(code, offset, callee, first_argument):
        if code.co_filename == filename and callee in watched:
            effects.append(watched[callee])

    def trace(frame, event, argument):
        if frame.f_code.co_filename == filename:
            if event == "exception":
                errors.append((frame.f_lineno, argument[0], argument[1].args))
            if event == "line":
                lines.append(frame.f_lineno)
        return trace

    sys.monitoring.use_tool_id(4, "stock tuple iterator")
    sys.monitoring.register_callback(4, sys.monitoring.events.CALL, call)
    sys.monitoring.set_events(4, sys.monitoring.events.CALL)
    previous = sys.gettrace()
    sys.settrace(trace)
    try:
        exec(compile(source, filename, "exec", dont_inherit=True, optimize=0), namespace)
    except Exception as error:
        outcome = (type(error), error.args)
    else:
        outcome = None
    finally:
        sys.settrace(previous)
        sys.monitoring.set_events(4, 0)
        sys.monitoring.register_callback(4, sys.monitoring.events.CALL, None)
        sys.monitoring.free_tool_id(4)
    return outcome, namespace, effects, errors, lines


def exact_pin(upstream):
    raw = STOCK["SUITE"]["pinned_source"](upstream, PIN, SHA)
    for preamble in (False, True):
        error, namespace, effects, errors, lines = execute(raw, preamble, pin=True)
        assert error is None and namespace["x"] == 7 and effects == ["iter"]
        assert errors == [(2, TypeError, ("'int' object is not iterable",))]
        assert 6 in lines and 3 not in lines
    return raw, """
#guard fixedPin pythonSource
#guard verifyIterator pythonSource .normal [("iter", thrown (typeError "'int' object is not iterable"))]
  1 [] [("x", .int 7)] [] true
"""


def controls():
    source = dedent("""
        first = 5
        data = (first, 6)
        acquire = iter
        advance = next
        cursor = acquire(data)
        alias = acquire(cursor)
        fresh = acquire(data)
        a = advance(alias)
        b = advance(cursor)
        c = advance(fresh)
        assert a == 5
        assert b == 6
        assert c == 5
        """)
    for preamble in (False, True):
        error, space, calls, errors, _ = execute(source, preamble)
        assert error is None and errors == [] and calls == ["iter"] * 3 + ["next"] * 3
        assert space["cursor"] is space["alias"] and space["cursor"] is not space["fresh"]
        assert (space["a"], space["b"], space["c"]) == (5, 6, 5)
    yield source, """
#guard verifyIterator pythonSource .normal
  [("acquire", .ok (.tupleIterator ⟨2⟩)), ("acquire", .ok (.tupleIterator ⟨2⟩)),
   ("acquire", .ok (.tupleIterator ⟨3⟩)), ("advance", .ok (.int 5)),
   ("advance", .ok (.int 6)), ("advance", .ok (.int 5))] 6
  [.returnedTuple [.int 5, .int 6], .tupleIteratorData [], .tupleIteratorData [.int 6]]
  [("cursor", .tupleIterator ⟨2⟩), ("alias", .tupleIterator ⟨2⟩), ("fresh", .tupleIterator ⟨3⟩),
   ("a", .int 5), ("b", .int 6), ("c", .int 5)]
"""

    source = dedent("""
        data = ()
        cursor = iter(data)
        previous = 17
        try:
            previous = next(cursor)
        except StopIteration as stopped:
            saved = stopped
        same = iter(cursor)
        next(same)
        """)
    for preamble in (False, True):
        error, space, calls, errors, _ = execute(source, preamble)
        assert error == (StopIteration, ()) and space["cursor"] is space["same"]
        assert space["previous"] == 17 and "stopped" not in space and space["saved"].args == ()
        assert calls == ["iter", "next", "iter", "next"]
        assert [error[1] for error in errors] == [StopIteration, StopIteration]
    yield source, """
#guard verifyIterator pythonSource (.raised stop)
  [("iter", .ok (.tupleIterator ⟨1⟩)), ("next", thrown stop),
   ("iter", .ok (.tupleIterator ⟨1⟩)), ("next", thrown stop)] 4 [.tupleIteratorData []]
  [("previous", .int 17), ("cursor", .tupleIterator ⟨1⟩), ("same", .tupleIterator ⟨1⟩),
   ("saved", .exceptionInstance (.empty .stopIteration))] ["stopped"]
"""

    source = dedent("""
        before = 19
        try:
            before = iter(object())
        except TypeError as rejected:
            saved = rejected
        assert before == 19
        """)
    message = "'object' object is not iterable"
    for preamble in (False, True):
        error, space, calls, _, _ = execute(source, preamble)
        assert error is None and space["before"] == 19 and calls == ["object", "iter"]
        assert space["saved"].args == (message,) and "rejected" not in space
    yield source, """
private def message := "'object' object is not iterable"
#guard verifyIterator pythonSource .normal
  [("object", .ok (.stockObject ⟨1⟩)), ("iter", thrown (typeError message))] 1
  [.stockObject ⟨1⟩] [("before", .int 19),
    ("saved", .exceptionInstance (.message .typeError (Core.Text.ofString message)))] ["rejected"]
"""

    for setup, expression, error, calls, lean_error, receipts, reached in (
        ("", "missing_iter(object())", (NameError, "name 'missing_iter' is not defined"), [],
         '.nameError "missing_iter"', '[]', '[]'),
        ("", "iter(missing, 0, object())", (NameError, "name 'missing' is not defined"), [],
         '.nameError "missing"', '[]', '[]'),
        ("iter = 0\n", "iter(object())", (TypeError, "'int' object is not callable"), ["object"],
         '.notCallable', '[("object", .ok (.stockObject ⟨1⟩)), ("iter", thrown .notCallable)]',
         '[.stockObject ⟨1⟩]'),
        ("", "iter()", (TypeError, "iter expected at least 1 argument, got 0"), ["iter"],
         'typeError "iter expected at least 1 argument, got 0"', '[("iter", thrown failure)]', '[]'),
        ("", "iter(1, 2, object())", (TypeError, "iter expected at most 2 arguments, got 3"), ["object", "iter"],
         'typeError "iter expected at most 2 arguments, got 3"',
         '[("object", .ok (.stockObject ⟨1⟩)), ("iter", thrown failure)]', '[.stockObject ⟨1⟩]'),
        ("data = (1,)\n", "next(data)", (TypeError, "'tuple' object is not an iterator"), ["next"],
         'typeError "\'tuple\' object is not an iterator"', '[("next", thrown failure)]', '[]'),
    ):
        source = setup + f"unchanged = 17\nunchanged = {expression}\n"
        for preamble in (False, True):
            outcome, space, reached_calls, _, _ = execute(source, preamble)
            assert outcome == (error[0], (error[1],)) and reached_calls == calls and space["unchanged"] == 17
        yield source, f"""
private def failure : RuntimeError := {lean_error}
#guard verifyIterator pythonSource (.raised failure) {receipts} 1 {reached} [("unchanged", .int 17)]
"""

    source = 'cursor = iter((3, "abc"))\nnumber = next(cursor)\nword = next(cursor)\n'
    for preamble in (False, True):
        outcome, space, calls, errors, _ = execute(source, preamble)
        assert outcome is None and errors == [] and calls == ["iter", "next", "next"]
        assert (space["number"], space["word"]) == (3, "abc")
    yield source, """
private def word := Core.Text.ofString "abc"
#guard verifyIterator pythonSource .normal
  [("iter", .ok (.tupleIterator ⟨1⟩)), ("next", .ok (.int 3)), ("next", .ok (.text word))]
  3 [.tupleIteratorData []] [("number", .int 3), ("word", .text word)]
"""

    source = "data = (1, 2)\nresult = 17\nresult = iter(iter(data), missing, object())\n"
    for preamble in (False, True):
        outcome, space, calls, _, _ = execute(source, preamble)
        assert outcome == (NameError, ("name 'missing' is not defined",))
        assert calls == ["iter"] and space["result"] == 17
    yield source, """
#guard verifyIterator pythonSource (.raised (.nameError "missing")) [("iter", .ok (.tupleIterator ⟨1⟩))]
  1 [.tupleIteratorData [.int 1, .int 2]] [("result", .int 17)]
"""

    # This control reaches the native final assertion with the opposite value.
    source = "try:\n    iter(5)\nexcept TypeError:\n    x = 8\nassert x == 7\n"
    for preamble in (False, True):
        outcome, space, calls, _, lines = execute(source, preamble, pin=True)
        assert outcome == (AssertionError, ()) and space["x"] == 8 and calls == ["iter"] and 5 in lines
    yield source, """
#guard verifyIterator pythonSource .assertionError [("iter", thrown (typeError "'int' object is not iterable"))]
  1 [] [("x", .int 8)] [] true
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    assert subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"],
                                   text=True).strip() == STOCK["SUITE"]["UPSTREAM_REVISION"]
    cases = list(controls())
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"),
                                            [exact_pin(args.upstream), *cases], LEAN, extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "pin": PIN, "sha256": SHA, "full_pin_completed": True,
                      "supplemental_placements": ["builtin", "preamble"], "native_assert_line": 6,
                      "fixed_profile_stop": "NameError: TypeError", "controls": len(cases)}))


if __name__ == "__main__":
    main()
