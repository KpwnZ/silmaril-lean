module

public import Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Checks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Modules (globalSlot)
open Lists (State)

public inductive StoreResult where
  | published (value : Int)
  | operandFailure | invalidReceiver | indexType | unhashableKey
  | bounds (index : Int) (length : Nat)
  | guarded (frozen : Bool)

public inductive StoreTarget where
  | list (values : List Int)
  | dict (entries : List (String × Int))

public structure StoreControl where
  name : String
  source : String
  expected : StoreResult
  target : StoreTarget
  events : List Int
  released : Bool := false

private def note :=
  "events=[0]\ndef note(mark,value):\n  events[0]=events[0],mark\n  return value\n"
private def listTarget := "[7,8]"
private def dictTarget := "{'b':7,'a':8}"
private def listContents : StoreTarget := .list [7,8]
private def dictContents : StoreTarget := .dict [("b",7),("a",8)]

private def setup (target : String) : String := note ++ "target=" ++ target ++ "\nalias=target\n"
private def runStore (stmt : String) : String :=
  "def store():\n  " ++ stmt ++ "\n  return len(target)\nout=store()"
private def lastValue := "\n  for item in target:\n    last=item\n  return last\nout=store()"
private def operands := "note(2,alias)[note(3,1)] = note(1,9)"
private def badKey := "note(2,alias)[note(3,[])] = note(1,9)"

public def subscriptControls : List StoreControl := [
  ⟨"subscript-once-and-live-receiver", setup listTarget ++
    "def choose():\n  alias[0]=77\n  return note(3,1)\n" ++
    "def store():\n  note(2,alias)[choose()] = note(1,9)" ++ lastValue,
    .published 9, .list [77,9], [1,2,3], false⟩,
  ⟨"subscript-negative-and-chained", setup listTarget ++
    "def store():\n  if True:\n    ([alias][0][-1]) = 14" ++ lastValue,
    .published 14, .list [7,14], [], false⟩,
  ⟨"subscript-dict-replace-and-insert", setup dictTarget ++
    runStore "alias['b'] = note(1,9); alias[\"c\"] = note(2,10)",
    .published 3, .dict [("b",9),("a",8),("c",10)], [1,2], false⟩,
  ⟨"subscript-rhs-fails-first", setup listTarget ++
    runStore "note(2,alias)[note(3,1)] = len(note(1,9))", .operandFailure, listContents, [1], false⟩,
  ⟨"subscript-receiver-fails-second", setup listTarget ++
    runStore "len(note(2,9))[note(3,1)] = note(1,9)", .operandFailure, listContents, [1,2], false⟩,
  ⟨"subscript-index-fails-third", setup listTarget ++
    runStore "note(2,alias)[len(note(3,9))] = note(1,9)", .operandFailure, listContents, [1,2,3], false⟩,
  ⟨"subscript-invalid-receiver-after-operands", setup listTarget ++
    runStore "note(2,7)[note(3,1)] = note(1,9)", .invalidReceiver, listContents, [1,2,3], false⟩,
  ⟨"subscript-invalid-list-index", setup listTarget ++ runStore badKey, .indexType, listContents, [1,2,3], false⟩,
  ⟨"subscript-negative-bounds", setup listTarget ++
    runStore "note(2,alias)[-3] = note(1,9)", .bounds (-3) 2, listContents, [1,2], false⟩,
  ⟨"subscript-mutable-dict-key-check", setup dictTarget ++ runStore badKey,
    .unhashableKey, dictContents, [1,2,3], false⟩,
  ⟨"subscript-active-list", setup listTarget ++ runStore ("for item in target:\n    " ++ operands),
    .guarded false, listContents, [1,2,3], true⟩,
  ⟨"subscript-active-dict-before-hash", setup dictTarget ++ runStore ("for item in target:\n    " ++ badKey),
    .guarded false, dictContents, [1,2,3], true⟩]

public def frozenStoreLabel := "pkg:frozen-store"
public def frozenStoreSource := "items=" ++ listTarget ++ "\ntable=" ++ dictTarget

private def loadedSetup (exported : String) : String :=
  "load('pkg:frozen-store', imported='" ++ exported ++ "')\n" ++ note ++ "target=imported\nalias=target\n"

public def frozenStoreControls : List StoreControl := [
  ⟨"subscript-frozen-list", loadedSetup "items" ++ runStore operands,
    .guarded true, listContents, [1,2,3], false⟩,
  ⟨"subscript-list-bounds-before-freeze", loadedSetup "items" ++
    runStore "note(2,alias)[note(3,9)] = note(1,9)", .bounds 9 2, listContents, [1,2,3], false⟩,
  ⟨"subscript-frozen-dict-before-hash", loadedSetup "table" ++ runStore badKey,
    .guarded true, dictContents, [1,2,3], false⟩]

private def int (n : Int) : Lists.Value := .scalar (.int n)

-- Each event stores the previous event chain alongside the new marker.
private def trace (state : State) : Nat → Lists.Value → Option (List Int)
  | 0, _ => none
  | _ + 1, .scalar (.int 0) => some []
  | fuel + 1, .tuple address => do
    let some ⟨.tuple [prior, .scalar (.int marker)] _, _⟩ := state.heap[address]? | none
    return (← trace state fuel prior) ++ [marker]
  | _ + 1, _ => none

private def targetMatches (state : State) (target : Lists.Value) (expected : StoreTarget) (frozen : Bool) : Bool :=
  match target, expected with
  | .list address, .list values =>
    state.heap[address]? == some ⟨.list (values.map int), frozen⟩
  | .dict address, .dict entries =>
    match state.heap[address]? with
    | some ⟨.dict actual, locked⟩ =>
      locked == frozen && actual.map (fun entry => (entry.key, entry.value)) ==
        entries.map (fun (name, value) => (.string name, int value))
    | _ => false
  | _, _ => false

private def errorMatches (target : Lists.Value) (result : StoreResult) (actual : Lists.Error) : Bool :=
  match result, actual with
  | .operandFailure, .builtinType .len (.scalar (.int 9)) => true
  | .invalidReceiver, .assignmentTarget | .indexType, .indexType | .unhashableKey, .unhashableKey (.list _) => true
  | .bounds want size, .indexRange actual length => actual == want && length == size
  | .guarded true, .frozen address | .guarded false, .activeIteration address => target.address? == some address
  | _, _ => false

private def caller : State :=
  ({ heap := #[⟨.list [int 63], false⟩], iterators := [0] } : State).write (globalSlot "marker") (int 42)

private def reached (control : StoreControl) (source : Modules.Source)
    (outcome : Modules.Result Modules.Published) (initiallyFrozen : Bool) : Bool := Id.run do
  let final := match outcome with
    | .ok _ state | .error _ state => state
  let frame := { final with slots := (Modules.enter source caller).slots }
  let .ok target := frame.bindingValue (globalSlot "target") | return false
  let .ok (.list events) := frame.bindingValue (globalSlot "events") | return false
  let some ⟨.list [history], _⟩ := final.heap[events]? | return false
  let restored := final.iterators == [0] &&
    (final.bindingValue (globalSlot "marker")).toOption == some (int 42)
  let sameAlias := (frame.bindingValue (globalSlot "alias")).toOption == some target
  let agrees := match control.expected, outcome with
    | .published value, .ok published _ =>
      published.exports.lookup "out" == some (int value) && targetMatches final target control.target true
    | expected, .error (.runtime error) _ =>
      errorMatches target expected error && targetMatches final target control.target initiallyFrozen &&
        (frame.bindingValue (globalSlot "out")).toOption.isNone
    | _, _ => false
  return restored && sameAlias && agrees && trace final (control.events.length + 2) history == some control.events

private def runPlain (control : StoreControl) : Bool := Id.run do
  let .ok parsed := parseUtf8 control.source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  return reached control resolved.source
    (Modules.initializeModule resolved.program (fun _ => none) resolved.source caller) false

private def runFrozen (control : StoreControl) : Bool := Id.run do
  let sources : Array Loader.TextEntry :=
    #[⟨frozenStoreSource.toUTF8, []⟩, ⟨control.source.toUTF8, [(frozenStoreLabel, 0)]⟩]
  let .ok prepared := Loader.prepare sources | return false
  let some consumer := prepared.manifest[1]? | return false
  match prepared.load 1 ⟨caller, []⟩ with
  | .error (.initialization 1 error) session =>
    return session.cache.map Prod.fst == [0] && reached control consumer.source (.error error session.runtime) true
  | _ => return false

#guard subscriptControls.all runPlain && frozenStoreControls.all runFrozen

private def normalizedStore : Bool := Id.run do
  let .ok parsed := parseUtf8 "def f():\n  receive()[key()] = rhs()".toUTF8 | return false
  let [command] := parsed.commands | return false
  match command.command with
  | .define "f" _ (.setIndex (.call (.scalar (.read "receive")) [] [] none none)
      (.call (.scalar (.read "key")) [] [] none none) (.call (.scalar (.read "rhs")) [] [] none none)) =>
    return command.applications.map (fun app => app.span.start.column) == [3, 13, 22]
  | _ => return false

#guard normalizedStore

/-- Boundary controls paired with pinned Go syntax acceptance. -/
public def subscriptAssignmentSyntax : List (String × String × Bool) := [
  ("subscript-module-store-outside-profile", "xs=[1]\nxs[0]=2", true),
  ("subscript-augmented-outside-profile", "def f(xs):\n  xs[0]+=2", true),
  ("subscript-mixed-pattern-outside-profile", "def f(xs):\n  a,xs[0]=(1,2)", true),
  ("subscript-field-outside-profile", "def f(xs):\n  xs.field=2", true),
  ("subscript-slice-target-outside-profile", "def f(xs):\n  xs[:1]=2", true),
  ("subscript-general-read-outside-profile", "def f(xs):\n  return xs[0]", true),
  ("subscript-missing-key-expression", "def f(xs):\n  xs[]=2", false)]

#guard subscriptAssignmentSyntax.all fun (_, source, _) => (frontendDiagnostic source).isSome

end Silmaril.Languages.Starlark.Frontend.Module
