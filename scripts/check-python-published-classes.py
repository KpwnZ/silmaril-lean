# SPDX-License-Identifier: MIT
"""Check published linked class results and stock linked isinstance against CPython."""

import argparse
import builtins
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


LINKED = runpy.run_path(str(Path(__file__).with_name("check-python-linked-class-results.py")))
STOCK = LINKED["STOCK"]
PIN = "tests/python/programs/original/lambda-py/python-reference/scope/class-bases-scope.py"
SHA = "b7108b483550b94fb085738b81a1a0673b9f1e1695cd991cf44b6f5885da7c49"
LEAN = LINKED["LEAN"] + """
private def publishedSpace (placement : Seeded.SeedPlacement) (object : Bool) : Namespace :=
  let space := Seeded.linkedClassSeed (supplyTruth (Seeded.legacySeed placement) placement)
    (Core.Text.ofString "checked_classes")
  let space := { space with builtins := ("isinstance", .builtin .isinstance) :: space.builtins }
  if object then Seeded.stockObjectSeed space else space

private def publishedModule (source : Source.Module) (expected : Completion) (frontier invocations : Nat)
    (classes : List ClassView) (calls : List String) (cells : List (Nat × Value) := [])
    (bindings : Bindings := []) (classBindings : List (String × Nat) := []) (absent : List String := [])
    (object : Bool := false) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let verify (placement : Seeded.SeedPlacement) : Bool := Id.run do
    let space := publishedSpace placement object
    let initial := State.ready (Seeded.callbackSession space startingHeap) compiled.instructions
    let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
    let (_, state) := runPrefix compiled.table 512 initial
    let .finished ordinary completion := state | return false
    let result := Seeded.run space compiled startingHeap
    let wanted : Except Seeded.ModuleFailure Unit := match expected with
      | .normal => .ok ()
      | .raised error => .error (.raised (.runtime error))
      | _ => .error .unsupported
    let bound name := (ordinary.globals name).map Seeded.seededValue
    return compareInvocations compiled.table rows 512 initial == some invocations &&
      completion == expected && result.completion == wanted &&
      result.residual.builtins == space.builtins && ordinary.heap.next == frontier && result.heap.next == frontier &&
      heapView ordinary.heap == heapView result.heap && classView result.heap == classes &&
      result.calls.map (·.callee) == calls && result.calls.all (·.observation.caught.isNone) &&
      cells.all (fun (address, value) => (result.heap.contents address).map Seeded.seededValue == some value) &&
      bindings.all (fun (name, value) => bound name == some value &&
        result.residual.lookupGlobal name == some value) &&
      classBindings.all (fun (name, address) =>
        match result.heap.contents address with
        | some (.linkedClass definition) =>
          bound name == some (.linkedClass definition) &&
          result.residual.lookupGlobal name == some (.linkedClass definition)
        | _ => false) &&
      absent.all (fun name => (bound name).isNone && (result.residual.lookupGlobal name).isNone)
  return verify .builtin && verify .preamble

private def publishedFixed (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let (events, state) := runPrefix compiled.table 512 (.ready (seed .empty) compiled.instructions)
  let .finished ordinary (.raised .missingBuildClass) := state | return false
  let failure := Core.Closure.RuntimeError.missingBuildClass
  return ordinary.heap.next == 0 && (ordinary.globals "S").isNone && events.length == 3 &&
    [Namespace.empty, Seeded.legacySeed .builtin, Seeded.legacySeed .preamble].all fun space =>
      let result := Seeded.run space compiled
      result.completion == .error (.raised (.runtime failure)) && result.heap.next == 0 &&
      result.residual.builtins == space.builtins && (result.residual.lookupGlobal "S").isNone &&
      result.calls.map (fun call => (call.callee, call.observation.result, call.observation.caught)) ==
        [("f", .error (.raised (.runtime failure)), none)]

private def prefixReceipts (source : Source.Module) (count : Nat) : Bool := Id.run do
  let .ok compiled := compile source | return false
  return [Seeded.SeedPlacement.builtin, .preamble].all fun placement =>
    let result := Seeded.run (publishedSpace placement false) compiled startingHeap
    match result.heap.contents 2 with
    | some (.linkedClass subclass) =>
      let expected : List (String × Result) :=
        [("f", .ok (.linkedClass subclass)), ("S", .ok (.linkedInstance ⟨⟨3⟩, ⟨2⟩⟩)),
         ("isinstance", .ok (.bool true)), ("___assertTrue", .ok .none)]
      result.calls.map (fun call => (call.callee, call.observation.result)) == expected.take count
    | _ => false
"""


def execute(source, helpers, preamble, *, object_seed=False):
    filename = "<published linked classes>"
    stock = {"__build_class__": builtins.__build_class__, "isinstance": isinstance,
             "NameError": NameError, "AssertionError": AssertionError}
    if object_seed:
        stock["object"] = object
    scope = {"__builtins__": stock, "__name__": "checked_classes"}
    (scope if preamble else stock).update(helpers)
    names = {helpers[name].__code__: name for name in ("___assertTrue", "___assertFail")}
    truth, fails, errors = [], [], []

    def trace(frame, event, argument):
        if event == "call":
            if names.get(frame.f_code) == "___assertTrue":
                truth.append(frame.f_locals["self"])
            elif names.get(frame.f_code) == "___assertFail":
                fails.append(frame.f_locals)
        if event == "exception" and frame.f_code.co_filename == filename:
            errors.append((frame.f_code.co_name, frame.f_lineno, type(argument[1]).__name__, str(argument[1])))
        return trace

    previous = sys.gettrace()
    sys.settrace(trace)
    try:
        exec(compile(source, filename, "exec", dont_inherit=True, optimize=0), scope)
    except (NameError, TypeError, AssertionError) as error:
        outcome = (type(error).__name__, str(error))
    else:
        outcome = None
    finally:
        sys.settrace(previous)
    return outcome, scope, truth, fails, errors


def pin_cases(raw, placements):
    lines = raw.splitlines(keepends=True)
    classes = '[(1, "C", none, []), (2, "S", some 1, [])]'
    instance = """[(3, .linkedInstanceData ⟨⟨3⟩, ⟨2⟩⟩ (some ⟨4⟩)), (4, .dictionaryData [])]
  [("s", .linkedInstance ⟨⟨3⟩, ⟨2⟩⟩)]"""
    for end, invocations, count in ((12, 1, 1), (13, 2, 2), (14, 3, 4), (16, 3, 4), (None, 0, 0)):
        source = raw if end is None else "".join(lines[:end])
        for helpers, preamble in placements:
            outcome, scope, truth, fails, errors = execute(source, helpers, preamble)
            assert outcome is None and not fails and "C" not in scope and "c" not in scope
            assert scope["S"].__base__.__name__ == "C"
            assert scope["S"].__base__.__qualname__ == "f.<locals>.C"
            if end != 12:
                assert type(scope["s"]) is scope["S"] and scope["s"].__dict__ == {}
            assert truth == ([True] if end is None or end >= 14 else [])
            assert errors == ([("<module>", 18, "NameError", "name 'C' is not defined")] if end is None else [])
        if end is None:
            yield source, """#guard match compile pythonSource with
  | .error (.source (.scalar .statementProfile)) => true
  | _ => false"""
            continue
        for helpers, preamble in [(None, False), *placements]:
            scope = {"__builtins__": {}}
            if helpers:
                scope["__builtins__"]["AssertionError"] = AssertionError
                (scope if preamble else scope["__builtins__"]).update(
                    {name: helpers[name] for name in ("___assertEqual", "___assertRaises")})
            try:
                exec(compile(source, PIN, "exec", dont_inherit=True, optimize=0), scope)
            except NameError as error:
                assert str(error) == "__build_class__ not found" and "S" not in scope
            else:
                raise AssertionError("missing builder did not stop the factory")
        calls = json.dumps(["f", "S", "isinstance", "___assertTrue"][:count])
        bindings = "[] []" if end == 12 else instance
        yield source, f"""#guard publishedModule pythonSource .normal {3 if end == 12 else 5} {invocations}
  {classes} {calls} {bindings} [("S", 2)] ["C", "c"]
#guard publishedFixed pythonSource
#guard prefixReceipts pythonSource {count}"""


def controls(raw, placements):
    prefix = "".join(raw.splitlines(keepends=True)[:9]) + "\n"
    source = "C = 17\n" + "".join(raw.splitlines(keepends=True)[:16])
    for helpers, preamble in placements:
        outcome, scope, truth, _, _ = execute(source, helpers, preamble)
        assert outcome is None and scope["C"] == 17 and scope["S"].__base__ is not scope["C"] and truth == [True]
    yield source, """#guard publishedModule pythonSource .normal 5 3
  [(1, "C", none, []), (2, "S", some 1, [])] ["f", "S", "isinstance", "___assertTrue"]
  [] [("C", .int 17)] [("S", 2)] ["c"]"""

    source = prefix + """S = f()
Ctor = S
S = f()
s = Ctor()
same = isinstance(s, Ctor)
different = isinstance(s, S)
"""
    for helpers, preamble in placements:
        outcome, scope, _, _, _ = execute(source, helpers, preamble)
        assert outcome is None and type(scope["s"]) is scope["Ctor"]
        assert scope["Ctor"].__qualname__ == scope["S"].__qualname__ and scope["Ctor"] is not scope["S"]
        assert scope["same"] is True and scope["different"] is False and "C" not in scope
    yield source, """#guard publishedModule pythonSource .normal 7 5
  [(1, "C", none, []), (2, "S", some 1, []), (3, "C", none, []), (4, "S", some 3, [])]
  ["f", "f", "Ctor", "isinstance", "isinstance"] [(6, .dictionaryData [])]
  [("s", .linkedInstance ⟨⟨5⟩, ⟨2⟩⟩), ("same", .bool true), ("different", .bool false)]
  [("Ctor", 2), ("S", 4)] ["C"]"""

    source = """def root():
    class Root:
        pass
    return Root

Root = root()

def leaf():
    class Middle(Root):
        pass
    class Leaf(Middle):
        def __init__(self, value, ignored):
            self.saved = value
    saved = Leaf
    return saved

Leaf = leaf()
Ctor = Leaf
probe = isinstance
s = Ctor(11, object())
___assertTrue(probe(s, Root))
___assertTrue(probe(s, Leaf))
___assertTrue(probe(s, object))
"""
    for helpers, preamble in placements:
        outcome, scope, truth, _, _ = execute(source, helpers, preamble, object_seed=True)
        assert outcome is None and truth == [True, True, True]
        assert type(scope["s"]).__mro__ == (scope["Leaf"], scope["Leaf"].__base__, scope["Root"], object)
        assert scope["s"].__dict__ == {"saved": 11} and "Middle" not in scope
    yield source, """#guard publishedModule pythonSource .normal 7 6
  [(1, "Root", none, []), (2, "Middle", some 1, []), (3, "Leaf", some 2, [])]
  ["root", "leaf", "object", "Ctor", "probe", "___assertTrue", "probe", "___assertTrue", "probe", "___assertTrue"]
  [(4, .stockObject ⟨4⟩), (6, .dictionaryData [(.text (Core.Text.ofString "saved"), .int 11)])]
  [("s", .linkedInstance ⟨⟨5⟩, ⟨3⟩⟩)] [("Root", 1), ("Leaf", 3), ("Ctor", 3)] ["Middle"] true"""

    for source, error, message, frontier, classes in (
        (prefix + "S = 17\nS = f(8)\n", ".positionalArity 0 1",
         "f() takes 0 positional arguments but 1 was given", 1, "[]"),
        (prefix.replace("S(C)", "S(missing_base)") + "S = 17\nS = f()\n", '.nameError "missing_base"',
         "name 'missing_base' is not defined", 2, '[(1, "C", none, [])]'),
    ):
        for helpers, preamble in placements:
            outcome, scope, _, _, _ = execute(source, helpers, preamble)
            assert outcome == ("TypeError" if frontier == 1 else "NameError", message)
            assert scope["S"] == 17 and "C" not in scope
        yield source, f"""#guard publishedModule pythonSource (.raised ({error})) {frontier} 1
  {classes} ["f"] [] [("S", .int 17)] [] ["C"]"""

    source = """def factory():
    class C:
        def __init__(self, n):
            self.reached = n
            return missing
    return C

C = factory()
s = 17
s = C(6)
"""
    for helpers, preamble in placements:
        outcome, scope, _, _, errors = execute(source, helpers, preamble)
        assert outcome == ("NameError", "name 'missing' is not defined") and scope["s"] == 17
        assert errors[0][0] == "__init__"
    yield source, """#guard publishedModule pythonSource (.raised (.nameError "missing")) 4 2
  [(1, "C", none, [])] ["factory", "C"]
  [(2, .linkedInstanceData ⟨⟨2⟩, ⟨1⟩⟩ (some ⟨3⟩)),
   (3, .dictionaryData [(.text (Core.Text.ofString "reached"), .int 6)])]
  [("s", .int 17)] [("C", 1)]"""

    for prepare, call, failure, error in (
        ("", "S(missing)", ("NameError", "name 'missing' is not defined"), '.nameError "missing"'),
        ("", "isinstance(missing, 0)", ("NameError", "name 'missing' is not defined"), '.nameError "missing"'),
        ("", "isinstance(s, 0)", ("TypeError", "isinstance() arg 2 must be a type, a tuple of types, or a union"),
         'Core.Closure.Class.typeError "isinstance() arg 2 must be a type, a tuple of types, or a union"'),
        ("isinstance = 0\n", "isinstance(s, S)", ("TypeError", "'int' object is not callable"), ".notCallable"),
    ):
        source = prefix + "S = f()\ns = S()\nanswer = 17\n" + prepare + f"answer = {call}\ntail = 8\n"
        callee = call.split("(")[0]
        for helpers, preamble in placements:
            outcome, scope, _, _, _ = execute(source, helpers, preamble)
            assert outcome == failure and scope["answer"] == 17 and "tail" not in scope
        yield source, f"""#guard publishedModule pythonSource (.raised ({error})) 5 3
  [(1, "C", none, []), (2, "S", some 1, [])] ["f", "S", "{callee}"] [(4, .dictionaryData [])]
  [("answer", .int 17)] [("S", 2)] ["C", "tail"]"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    assert subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"],
                                   text=True).strip() == STOCK["SUITE"]["UPSTREAM_REVISION"]
    basis, preamble = STOCK["PRIOR"]["pinned_helpers"](args.upstream, ("___assertTrue", "___assertFail"))
    placements = ((basis, False), (preamble, True))
    raw = STOCK["SUITE"]["pinned_source"](args.upstream, PIN, SHA)
    pins = list(pin_cases(raw, placements))
    cases = list(controls(raw, placements))
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as temporary:
        fixture = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture, fixture.with_suffix(".lean"), [*pins, *cases], LEAN,
                                            extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "sha256": SHA, "cpython_full_pin_completed": True,
                      "checked_prefix_through_line": 16, "last_reached_statement_line": 14,
                      "full_pin_checked": False, "next_cutoff_line": 17, "controls": len(cases),
                      "supplemental_placements_completed": ["builtin", "preamble"],
                      "fixed_profiles_prefix_error": "NameError: __build_class__ not found"}))


if __name__ == "__main__":
    main()
