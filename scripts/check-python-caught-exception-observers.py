# SPDX-License-Identifier: MIT
"""Compare checked caught-exception observers with CPython 3.13.5."""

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
PINS = {
    "except-as.py": "876a22ea189892f4f27e4dbefbfdcd44a85e60a6fb30f5576869387171b80044",
    "invalid-reraise.py": "97e5ac583263e7a598f6480e1131f21aa6b1b11eb5075ea0ef0b053d7b376812",
}
RERAISE = "No active exception to reraise"

LEAN = TRY["LEAN"] + """
private def observerSeed (placement : Seeded.SeedPlacement) (extras : Bindings) : Namespace :=
  match placement with
  | .builtin => { builtins := extras, moduleGlobals := [] }
  | .preamble => { builtins := [], moduleGlobals := extras }

private def observe (source : Source.Module) (extras : Bindings) (expected : Completion)
    (receipts : List (String × Result)) (invocations : Nat)
    (bindings : Bindings := []) (absent : List String := []) (allocated : Nat := 0) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  let verify (placement : Seeded.SeedPlacement) : Bool := Id.run do
    let space := observerSeed placement extras
    let initial := State.ready (Seeded.callbackSession space startingHeap) compiled.instructions
    let (_, state) := runPrefix compiled.table 512 initial
    let .finished ordinary completion := state | return false
    let result := Seeded.run space compiled startingHeap
    let wanted : Except Seeded.ModuleFailure Unit := match expected with
      | .normal => .ok ()
      | .raised error => .error (.raised (.runtime error))
      | _ => .error .unsupported
    let bound name := (ordinary.globals name).map Seeded.seededValue
    let moduleBinding name := result.residual.lookupGlobal name
    let reached := List.range allocated |>.map fun i => some (Value.stockObject ⟨i + 1⟩)
    return compareTryInvocations compiled.table rows 512 initial == some invocations &&
      completion == expected && result.completion == wanted && result.residual.builtins == space.builtins &&
      ordinary.heap.next == allocated + 1 && result.heap.next == allocated + 1 &&
      heapView ordinary.heap == heapView result.heap && heapView result.heap == some (.int 37) :: reached &&
      result.calls.map (fun call => (call.callee, call.observation.result)) == receipts &&
      result.calls.all (·.observation.caught.isNone) &&
      bindings.all (fun (name, value) => bound name == some value && moduleBinding name == some value) &&
      absent.all (fun name => (bound name).isNone && (moduleBinding name).isNone)
  return verify .builtin && verify .preamble

private def text := Core.Text.ofString
private def stock : Bindings :=
  [("Exception", .exceptionClass .exception), ("NameError", .exceptionClass .nameError),
   ("AssertionError", .exceptionClass .assertionError), ("RuntimeError", .exceptionClass .runtimeError),
   ("object", .stockObjectClass), ("isinstance", .builtin .isinstance), ("str", .builtin .str),
   ("___assertIn", .helper .assertIn), ("___assertTrue", .helper .assertTrue), ("___fail", .helper .assertFail)]

private def reraiseText := text "No active exception to reraise"

private def fixedStop (source : Source.Module) (missing : String) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let error := Core.Closure.RuntimeError.nameError missing
  let (_, state) := runPrefix compiled.table 512 (.ready (seed .empty) compiled.instructions)
  let .finished ordinary (.raised reached) := state | return false
  return reached == error && heapView ordinary.heap == [] &&
    [Namespace.empty, Seeded.legacySeed .builtin, Seeded.legacySeed .preamble].all fun space =>
      let result := Seeded.run space compiled
      result.completion == .error (.raised (.runtime error)) &&
        heapView result.heap == [] && result.calls.isEmpty
"""


def execute(source, supplemental, preamble):
    """Run the exact source with explicit bindings and record reached stock calls."""
    scope = {"__builtins__": {}}
    (scope if preamble else scope["__builtins__"]).update(supplemental)
    filename = "<caught exception observations>"
    calls, errors = [], []
    watched = {supplemental[name]: name for name in (
        "str", "isinstance", "object", "___assertIn", "___assertTrue", "___fail") if name in supplemental}

    def observe_call(code, offset, callee, first_argument):
        if code.co_filename == filename and callee in watched:
            calls.append(watched[callee])

    def trace(frame, event, arg):
        if frame.f_code.co_filename == filename and event == "exception":
            errors.append((frame.f_lineno, type(arg[1]), arg[1].args))
        return trace

    sys.monitoring.use_tool_id(4, "caught exception observers")
    sys.monitoring.register_callback(4, sys.monitoring.events.CALL, observe_call)
    sys.monitoring.set_events(4, sys.monitoring.events.CALL)
    previous = sys.gettrace()
    sys.settrace(trace)
    try:
        exec(compile(source, filename, "exec", dont_inherit=True, optimize=0), scope)
    except Exception as caught:
        outcome = (type(caught), caught.args)
    else:
        outcome = None
    finally:
        sys.settrace(previous)
        sys.monitoring.set_events(4, 0)
        sys.monitoring.register_callback(4, sys.monitoring.events.CALL, None)
        sys.monitoring.free_tool_id(4)
    return outcome, scope, calls, errors


def exact_pins(upstream, placements):
    prefix = "tests/python/programs/original/lambda-py/python-reference/exceptions/"
    cases = (
        ("except-as.py", ("Exception", "isinstance", "___assertTrue"),
         ["isinstance", "___assertTrue"], (2, Exception, ("just testing scope",)), """
#guard observe pythonSource (stock.filter fun b => ["Exception", "isinstance", "___assertTrue"].contains b.1)
  .normal [("isinstance", .ok (.bool true)), ("___assertTrue", .ok .none)] 1 [] ["e"]
#guard fixedStop pythonSource "Exception"
"""),
        ("invalid-reraise.py", ("RuntimeError", "str", "___assertIn", "___fail"),
         ["str", "___assertIn"], (2, RuntimeError, (RERAISE,)), """
#guard observe pythonSource (stock.filter fun b => ["RuntimeError", "str", "___assertIn", "___fail"].contains b.1)
  .normal [("str", .ok (.text reraiseText)), ("___assertIn", .ok .none)] 1 [] ["e"]
#guard fixedStop pythonSource "RuntimeError"
"""),
    )
    for filename, names, calls, original, guard in cases:
        raw = STOCK["SUITE"]["pinned_source"](upstream, prefix + filename, PINS[filename])
        for entries, preamble in placements:
            bindings = {name: entries[name] for name in names}
            error, scope, reached, errors = execute(raw, bindings, preamble)
            assert error is None and "e" not in scope and reached == calls and errors == [original]
        yield raw, guard


def controls(placements):
    source = dedent(r"""
        convert = str
        probe = isinstance
        contains = ___assertIn
        Handler = RuntimeError
        try:
            raise
        except Handler as e:
            saved = e
            message = convert(saved)
            parent = probe(saved, Exception)
            unrelated = probe(saved, NameError)
            as_text = probe(saved, str)
            as_object = probe(saved, object)
            contains("exception to", message)
            contains("", message)
        """)
    for entries, preamble in placements:
        error, scope, calls, _ = execute(source, entries, preamble)
        assert error is None and "e" not in scope
        assert type(scope["saved"]) is RuntimeError and scope["saved"].args == (RERAISE,)
        assert scope["message"] == RERAISE and scope["parent"] is True and scope["unrelated"] is False
        assert scope["as_text"] is False and scope["as_object"] is True
        assert calls == ["str", *(["isinstance"] * 4), "___assertIn", "___assertIn"]
    yield source, """
#guard observe pythonSource stock .normal
  [("convert", .ok (.text reraiseText)), ("probe", .ok (.bool true)), ("probe", .ok (.bool false)),
   ("probe", .ok (.bool false)), ("probe", .ok (.bool true)), ("contains", .ok .none), ("contains", .ok .none)] 7
  [("saved", .exceptionInstance (.message .runtimeError reraiseText)), ("message", .text reraiseText),
   ("parent", .bool true), ("unrelated", .bool false), ("as_text", .bool false), ("as_object", .bool true)] ["e"]
"""

    for raised, args, substring, payload, value in (
        ("Exception", (), '""', ".empty .exception", 'text ""'),
        (r'Exception("a\ud800βb")', ("a\ud800βb",), r'"\ud800β"',
         ".text (⟨[97, 55296, 946, 98], by decide⟩)", "⟨[97, 55296, 946, 98], by decide⟩"),
    ):
        source = f"""try:
    raise {raised}
except Exception as e:
    saved = e
    message = str(saved)
    ___assertIn({substring}, message)
"""
        for entries, preamble in placements:
            error, scope, calls, _ = execute(source, entries, preamble)
            assert error is None and "e" not in scope and type(scope["saved"]) is Exception
            assert scope["saved"].args == args and scope["message"] == (args[0] if args else "")
            assert calls == ["str", "___assertIn"]
        yield source, f"""
#guard observe pythonSource stock .normal [("str", .ok (.text ({value}))), ("___assertIn", .ok .none)] 2
  [("saved", .exceptionInstance ({payload})), ("message", .text ({value}))] ["e"]
"""

    source = dedent("""
        try:
            raise
        except RuntimeError as e:
            before = object()
            ___assertIn("wrong", str(e))
        finally:
            after = object()
        """)
    for entries, preamble in placements:
        error, scope, calls, _ = execute(source, entries, preamble)
        assert error == (AssertionError, (("wrong", RERAISE),))
        assert "e" not in scope and scope["before"] is not scope["after"]
        assert calls == ["object", "str", "___assertIn", "object"]
    yield source, """
private def failure := Core.Closure.RuntimeError.raisedInstance (.assertionTextPair (text "wrong") reraiseText)
#guard observe pythonSource stock (.raised failure)
  [("object", .ok (.stockObject ⟨1⟩)), ("str", .ok (.text reraiseText)),
   ("___assertIn", .error (.raised (.runtime failure))), ("object", .ok (.stockObject ⟨2⟩))] 3
  [("before", .stockObject ⟨1⟩), ("after", .stockObject ⟨2⟩)] ["e"] 2
"""

    source = dedent("""
        try:
            ___assertIn("ab", "a-b")
        except AssertionError as e:
            saved = e
            checked = isinstance(e, Exception)
        """)
    for entries, preamble in placements:
        error, scope, calls, _ = execute(source, entries, preamble)
        assert error is None and calls == ["___assertIn", "isinstance"] and "e" not in scope
        assert scope["checked"] is True and scope["saved"].args == (("ab", "a-b"),)
    yield source, """
private def pair := Core.Closure.ExceptionInstance.assertionTextPair (text "ab") (text "a-b")
#guard observe pythonSource stock .normal
  [("___assertIn", .error (.raised (.runtime (.raisedInstance pair)))), ("isinstance", .ok (.bool true))]
  2 [("saved", .exceptionInstance pair), ("checked", .bool true)] ["e"]
"""

    for arguments, allocated in (("missing, object()", 0), ("object(), missing", 1)):
        source = f"""try:
    raise
except RuntimeError as e:
    ___assertIn({arguments})
"""
        for entries, preamble in placements:
            error, scope, calls, _ = execute(source, entries, preamble)
            assert error == (NameError, ("name 'missing' is not defined",)) and "e" not in scope
            assert calls == ["object"] * allocated
        receipts = '[("object", .ok (.stockObject ⟨1⟩))]' if allocated else "[]"
        yield source, f"""
#guard observe pythonSource stock (.raised (.nameError "missing")) {receipts} 1 [] ["e"] {allocated}
"""

    for setup, statement, observed, receipts, message, failure in (
        ("___assertIn = 7", '___assertIn("active", str(e))', ["str"],
         '[("str", .ok (.text reraiseText)), ("___assertIn", .error (.raised (.runtime .notCallable)))]',
         "'int' object is not callable", ".notCallable"),
        ("str = 7", '___assertIn("active", str(e))', [],
         '[("str", .error (.raised (.runtime .notCallable)))]',
         "'int' object is not callable", ".notCallable"),
        ("Filter = 7", "isinstance(e, Filter)", ["isinstance"],
         '[("isinstance", .error (.raised (.runtime failure)))]',
         "isinstance() arg 2 must be a type, a tuple of types, or a union",
         'Core.Closure.Class.typeError "isinstance() arg 2 must be a type, a tuple of types, or a union"'),
    ):
        source = f"""{setup}
try:
    raise
except RuntimeError as e:
    {statement}
"""
        for entries, preamble in placements:
            error, scope, calls, _ = execute(source, entries, preamble)
            assert error == (TypeError, (message,)) and calls == observed and "e" not in scope
        yield source, f"""
private def failure : Core.Closure.RuntimeError := {failure}
#guard observe pythonSource stock (.raised failure) {receipts} 1 [] ["e"]
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    assert subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"],
                                   text=True).strip() == STOCK["SUITE"]["UPSTREAM_REVISION"]
    stock = dict(Exception=Exception, NameError=NameError, AssertionError=AssertionError,
                 RuntimeError=RuntimeError, object=object, isinstance=isinstance, str=str)
    helpers = STOCK["PRIOR"]["pinned_helpers"](args.upstream, ("___assertIn", "___assertTrue", "___fail"))
    placements = [(stock | entries, preamble) for entries, preamble in zip(helpers, (False, True), strict=True)]
    pins = list(exact_pins(args.upstream, placements))
    cases = list(controls(placements))
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"), [*pins, *cases], LEAN,
                                            extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "completed_pins": PINS, "controls": len(cases),
                      "supplemental_placements": ["builtin", "preamble"],
                      "fixed_profile_stops": {"except-as.py": "Exception", "invalid-reraise.py": "RuntimeError"}}))


if __name__ == "__main__":
    main()
