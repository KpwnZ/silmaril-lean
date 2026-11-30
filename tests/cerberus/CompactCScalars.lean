module

public meta import Silmaril.Compiler.C.Compact.Scalars.Codec
import Silmaril.Compiler.C.Compact.Scalars.Thms
public meta import Silmaril.Compiler.Native.Frontend.Defs
public meta import Silmaril.Compiler.Native.TargetCoherence.Defs
public meta import Silmaril.Cerberus.Elaboration.Functions.Defs
public meta import Silmaril.Cerberus.Core.Outcome.Defs
public meta import Silmaril.Cerberus.Core.CallReach.Defs

/-! Executable scalar fixtures run the actual frontend, selected elaborator
and bounded Core dynamics. The kernel-checked generic laws live in Scalars.Thms. -/

public meta section

open Silmaril.Compiler.C.Compact.Scalars
open Silmaril.Cerberus Silmaril.Cerberus.Core Silmaril.Cerberus.Core.Dynamics
open Silmaril.Cerberus.Elaboration
open Silmaril.Compile.C.Sem

private def checked {α : Type} : Except String α → IO α
  | .ok value => pure value
  | .error why => throw (IO.userError why)

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def decodeFixture (text : String) : IO (List IntType × Expr) := do
  let (scope, expr) ← checked (Expr.decode text)
  check "fixture wire bytes are noncanonical" (expr.encode scope == text)
  return (scope, expr)

private def withInput (value : Int) (index : Nat) : Option Int :=
  if index = 0 then some value else none

private def expectValue (expr : Expr) (input expected : Int) : IO Unit :=
  match expr.eval (withInput input) with
  | .ok actual => check s!"compact scalar at {input}: expected {expected}, observed {actual}"
      (actual == expected)
  | .error _ => throw (IO.userError s!"compact scalar unexpectedly stopped on {input}")

private def runtimePath : System.FilePath :=
  "corpus/sqlite/semantic-inputs/3.54.1/default/x86_64/O2/global-version/runtime.sexp"

private def runtimeFromCapture : IO Functions.RuntimeInputs := do
  let text ← IO.FS.readFile runtimePath
  let document ← checked ((Codec.WellFormed.parseDocument text).mapError reprStr)
  return {stdlib := document.bindings.stdlib, impl := document.bindings.impl, aliases := []}

private def frontend (source : String) : IO Ail.TypedProgram :=
  checked ((Silmaril.Compiler.Native.Frontend.run source.toUTF8).map (·.program))

private def elaborate (runtime : Functions.RuntimeInputs) (ail : Ail.TypedProgram) :
    Except Silmaril.Cerberus.Elaboration.State.Error Codec.FileBindings :=
  (Functions.elaborate Silmaril.Compiler.Native.TargetCoherence.linuxLP64
    Target.emptyEnvironment runtime ail ⟨⟨[]⟩, 100, 100000⟩).1

private def runProcedure (bindings : Codec.FileBindings) (name : String)
    (inputs : List Mem.Concrete.MemoryValue) (env : Dynamics.Env := ∅)
    (memory : Mem.Concrete.State := {}) : IO (Option Outcome × Mem.Concrete.State) := do
  let some (symbol, .procedure _ _ _ params body) :=
    bindings.funs.find? (fun (sym, _) => sym.description == .id name)
    | throw (IO.userError s!"missing elaborated procedure {name}")
  let some (_, (_, _, _, metadata, _, _)) := bindings.funInfo.find? (fun (sym, _) => sym.key == symbol.key)
    | throw (IO.userError s!"missing parameter metadata for {name}")
  check s!"wrong argument count for {name}" (params.length == inputs.length && metadata.length == inputs.length)
  let file := bindings.toFile
  let mut arguments := []
  let mut memory := memory
  for ((formal, _), ((expectedFormal, ty), value)) in params.zip (metadata.zip inputs) do
    check s!"inconsistent parameter symbol in {name}" (expectedFormal.map Sym.key == some formal.key)
    let layout ← checked ((Mem.Concrete.typeLayout 64 file.tagDefs ty).mapError reprStr)
    let (pointer, allocated) ← checked ((Mem.Concrete.allocateTyped file.tagDefs memory layout.align ty).mapError reprStr)
    let (_, stored) ← checked ((Mem.Concrete.storeTyped file.tagDefs allocated ty pointer value).mapError reprStr)
    memory := stored
    arguments := (formal, .object (.pointer pointer)) :: arguments
  let result := run file ∅ 2000
    ⟨.effectExpr body (extendEnv arguments.reverse env), [.procedureReturn (CallReach.bodyLabels body)], memory⟩
  return (result.ending, result.finalState.memory)

private def expectCoreInt (name : String) (result : Option Outcome) (expected : Int) : IO Unit :=
  match result with
  | some (.defined (.loaded (.specified (.integer actual)))) =>
      check s!"{name}: expected {expected}, observed {actual}" (actual == expected)
  | _ => throw (IO.userError s!"{name}: Core ended with {(observation result).json.compress}")

private def checkAilCore (ail : Ail.TypedProgram) (bindings : Codec.FileBindings)
    (name : String) (inputs : List (IntType × Int)) (expected : Int) : IO Unit := do
  let some (symbol, _) := ail.2.functionDefinitions.find? (fun (sym, _) => sym.description == .id name)
    | throw (IO.userError s!"missing Ail function {name}")
  let values := inputs.map Prod.snd
  match C0.callFn (C0.prepare ail) 200 symbol values {} with
  | .ok (actual, _) => check s!"{name}: C0 disagreed at {values}" (actual == expected)
  | .error _ => throw (IO.userError s!"{name}: C0 stopped at {values}")
  let (ending, _) ← runProcedure bindings name (inputs.map fun (ty, value) => .integer ty.cInteger value)
  expectCoreInt name ending expected

private def casts (runtime : Functions.RuntimeInputs) : IO Unit := do
  let (_, unsigned) ← decodeFixture (include_str "compact-c-scalars/cast-unsigned.sexp")
  let (_, signed) ← decodeFixture (include_str "compact-c-scalars/cast-signed.sexp")
  let (_, literal) ← decodeFixture (include_str "compact-c-scalars/literal.sexp")
  expectValue literal 0 1
  let ail ← frontend (include_str "compact-c-scalars/cast.c")
  let bindings ← checked ((elaborate runtime ail).mapError reprStr)
  checkAilCore ail bindings "scalar_literal" [] 1
  for (input, expected) in [(255, 255), (256, 0), (257, 1), (18446744073709551615, 255)] do
    expectValue unsigned input expected
    checkAilCore ail bindings "scalar_unsigned" [(.ulong, input)] expected
  for input in [-128, -1, 0, 127] do
    expectValue signed input input
    checkAilCore ail bindings "scalar_signed" [(.int, input)] input
  for (input, expected) in [(-129, 127), (128, -128)] do
    match signed.eval (withInput input) with
    | .error (.unsupported "compact scalar signed cast outside destination range") => pure ()
    | _ => throw (IO.userError s!"expected signed cast rejection for {input}")
    checkAilCore ail bindings "scalar_signed" [(.int, input)] expected
  match unsigned.eval (withInput (-1)), unsigned.eval (fun _ => none) with
  | .error (.unsupported "compact scalar slot outside its type range"),
    .error (.unsupported "missing compact scalar slot") => pure ()
  | _, _ => throw (IO.userError "expected out-of-range and missing slot stops")
  check "negative signed input did not reduce to the unsigned residue"
    ((IntType.uchar.cast (-1)).toOption == some 255)
  for (ty, upper) in [(IntType.int, 2147483647), (.uint, 4294967295),
      (.long, 9223372036854775807), (.ulong, 18446744073709551615)] do
    let (_, boundary) ← decodeFixture ((Expr.literal ty upper).encode [])
    expectValue boundary 0 upper
    check "literal above its annotated range was admitted"
      (!(Expr.decode ((Expr.literal ty (upper + 1)).encode [])).isOk)
  for text in [
      "(compact-c-scalars-v1 ($list (i32)) (slot (u32) 0))",
      "(compact-c-scalars-v1 ($list (i32)) (slot (i32) 1))",
      "(compact-c-scalars-v1 ($list) (lit (i32) 2147483648))",
      "(compact-c-scalars-v1 ($list) (lit (u8) 1))",
      "(compact-c-scalars-v1 ($list) (lit (i32) -1))",
      "(compact-c-scalars-v1 ($list) (lit (f64) 1))",
      "(compact-c-scalars-v1 ($list) (lit (i32) 1)) trailing"] do
    check s!"scalar wire unexpectedly admitted {text}" (!(Expr.decode text).isOk)
  let depthLimit := (List.range 255).foldl (fun expr _ => Expr.cast .int expr) (.literal .int 1)
  check "scalar reader rejected node 256" (Expr.decode (depthLimit.encode [])).isOk
  check "scalar reader admitted node 257" (!(Expr.decode ((Expr.cast .int depthLimit).encode [])).isOk)
  check "scalar reader admitted 257 slots"
    (!(Expr.decode (literal.encode (List.replicate 257 .int))).isOk)
  check "scalar reader admitted more than 16 KiB"
    (!(Expr.decode (String.ofList (List.replicate 16384 ' ') ++ literal.encode [])).isOk)
  IO.println "PASS integer fixtures: nine compact/Ail/Core agreements and two signed range rejections with C0/Core wrap"

private def floating (runtime : Functions.RuntimeInputs) : IO Unit := do
  let ail ← frontend (include_str "compact-c-scalars/float.c")
  let bindings ← checked ((elaborate runtime ail).mapError reprStr)
  let cases : List (UInt64 × UInt64 × Int) := [
    (0x4340000000000000, 0x3ff0000000000000, 1),
    (0x4340000000000000, 0x4000000000000000, 0),
    (0x8000000000000000, 0, 1),
    (0x7ff0000000000000, 0xfff0000000000000, 0),
    (0x7ff8000000000001, 0x3ff0000000000000, 0)]
  for (left, right, expected) in cases do
    let (ending, _) ← runProcedure bindings "scalar_compare"
      [.floating .double ⟨left⟩, .floating .double ⟨right⟩]
    expectCoreInt "binary64 sum/equality" ending expected
  IO.println "PASS binary64: nearest-even tie, representable increment, signed zero, infinities and NaN"

private def namedArray (runtime : Functions.RuntimeInputs) : IO Unit := do
  let ail ← frontend (include_str "compact-c-scalars/string.c")
  let bindings ← checked ((elaborate runtime ail).mapError reprStr)
  let [(symbol, .definition (_, .mk _ (.array (.mk _ (.basic (.integer .char))) (some 3))) initializer)]
      := bindings.globs
    | throw (IO.userError "expected one elaborated named char[3] definition")
  check "unexpected global initializer symbol" (symbol.description == .objectAddress "scalar_label")
  let initialized := run bindings.toFile ∅ 2000 ⟨.effectExpr initializer ∅, [], {}⟩
  let some (.defined (.object (.pointer pointer@(.allocated id address)))) := initialized.ending
    | throw (IO.userError "initializer did not yield an allocated pointer")
  let (ending, memory) ← runProcedure bindings "scalar_decay" []
    (extendEnv [(symbol, .object (.pointer pointer))] ∅) initialized.finalState.memory
  let some (.defined (.loaded (.specified (.pointer (.allocated returnedId returnedAddress))))) := ending
    | throw (IO.userError "decay did not return a specified allocated pointer")
  let some allocation := memory.allocations.lookup id
    | throw (IO.userError "named array allocation missing")
  check "decay provenance or offset differs" (returnedId == id && returnedAddress == address &&
    allocation.base == address && allocation.size == 3)
  let bytes := (List.range 3).map (fun offset => Mem.Concrete.readByte (address + offset) memory.bytes)
  check "named char array bytes or terminator differ" (bytes == [some 65, some 90, some 0])
  IO.println "PASS named char array: actual initializer bytes [65, 90, 0], getter returns base with matching allocation ID"

private def rejects (runtime : Functions.RuntimeInputs) : IO Unit := do
  for (source, expected) in [
      ("int reject(double x) { return x > 1.0; }",
        "unsupported: exact OCaml float_of_string translation is not ported"),
      ("int reject(double x) { return (int)x; }",
        "unsupported: integer cast source is not a direct integer"),
      ("double reject(double x) { return x; }",
        "defined-function variadics, noreturn or unsupported return types are not ported")] do
    let ail ← frontend source
    match elaborate runtime ail with
    | .error (.message message) =>
        check s!"expected elaboration rejection {expected}, observed {message}" (message == expected)
    | _ => throw (IO.userError s!"expected elaboration rejection for {source}")
  let anonymous ← frontend "const char *reject(void) { return \"AZ\"; }"
  check "anonymous string literal unexpectedly elaborated" (!(elaborate runtime anonymous).isOk)
  IO.println "PASS selected Ail elaborator rejects float literal, explicit float cast, float return and anonymous string object"

def main : List String → IO Unit
  | ["--render", path] => do
      let (scope, expr) ← checked (Expr.decode (← IO.FS.readFile path))
      IO.print (expr.encode scope)
  | [] => do
      let runtime ← runtimeFromCapture
      casts runtime
      floating runtime
      namedArray runtime
      rejects runtime
  | _ => throw (IO.userError "expected no arguments or --render PATH")
