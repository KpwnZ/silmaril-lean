module

public import Silmaril.Servers.Redis.Data.Arrays.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs
public import Silmaril.Servers.Redis.StringArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.ArrayArgv

open ListArgv (ascii)

inductive Name where
  | arset | armset | arget | armget | argetrange | ardel | ardelrange | arlen | arcount
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .arset => ascii "ARSET"
  | .armset => ascii "ARMSET"
  | .arget => ascii "ARGET"
  | .armget => ascii "ARMGET"
  | .argetrange => ascii "ARGETRANGE"
  | .ardel => ascii "ARDEL"
  | .ardelrange => ascii "ARDELRANGE"
  | .arlen => ascii "ARLEN"
  | .arcount => ascii "ARCOUNT"

def name? (word : Bytes) : Option Name :=
  ([.arset, .armset, .arget, .armget, .argetrange, .ardel, .ardelrange, .arlen, .arcount] :
    List Name).find? (fun name => word == name.token)

inductive Error where
  | wrongArity (name : Name)
  | indexSyntax
  deriving DecidableEq, Repr

/-- Admit canonical decimal spellings up to 21 bytes (a sign and 20 digits).
Preserve the mathematical integer for the handler's LP64 conversion and error order. -/
def index? (word : Bytes) : Option Int :=
  if (word.drop 21).isEmpty then ListArgv.decimal? word else none

def indexPairs? {α : Type} (read : Bytes → Option α) (args : List Bytes) :
    Option (List (Int × α)) := do
  let pairs ← StringArgv.Internal.readPairs args []
  pairs.mapM fun (first, second) => return (← index? first, ← read second)

def require {α : Type} (reason : Error) (result : Option α) : Except Error α :=
  result.elim (.error reason) .ok

def readPairs {α : Type} (name : Name) (read : Bytes → Option α) (args : List Bytes) :
    Except Error (List (Int × α)) :=
  if args.length % 2 = 0 then require .indexSyntax (indexPairs? read args)
  else .error (.wrongArity name)

def decodeArgs : Name → List Bytes → Except Error Data.Arrays.Command
  | .arset, key :: word :: value :: rest => do
    return .arset key (← require .indexSyntax (index? word)) value rest
  | .armset, key :: args => do
    match ← readPairs .armset some args with
    | [] => throw (.wrongArity .armset)
    | (index, value) :: rest => return .armset key index value rest
  | .arget, [key, word] => do
    return .arget key (← require .indexSyntax (index? word))
  | .armget, key :: word :: rest => do
    return .armget key (← require .indexSyntax (index? word))
      (← require .indexSyntax (rest.mapM index?))
  | .argetrange, [key, first, last] => do
    return .argetrange key (← require .indexSyntax (index? first))
      (← require .indexSyntax (index? last))
  | .ardel, key :: word :: rest => do
    return .ardel key (← require .indexSyntax (index? word))
      (← require .indexSyntax (rest.mapM index?))
  | .ardelrange, key :: args => do
    match ← readPairs .ardelrange index? args with
    | [] => throw (.wrongArity .ardelrange)
    | (first, last) :: rest => return .ardelrange key first last rest
  | .arlen, [key] => .ok (.arlen key)
  | .arcount, [key] => .ok (.arcount key)
  | name, _ => .error (.wrongArity name)

/-- Only an unselected name falls through to the previous router. -/
def decode : List Bytes → Option (Except Error Data.Arrays.Command)
  | [] => none
  | word :: args => (name? (foldName word)).map fun name => decodeArgs name args

namespace Grammar

def Index (word : Bytes) (value : Int) : Prop :=
  word.length ≤ 21 ∧ ListArgv.Grammar.Decimal word value

inductive Arguments : Name → List Bytes → Data.Arrays.Command → Prop where
  | arset {key word value rest index} : index? word = some index →
      Arguments .arset (key :: word :: value :: rest) (.arset key index value rest)
  | armset {key args index value rest} :
      readPairs .armset some args = .ok ((index, value) :: rest) →
      Arguments .armset (key :: args) (.armset key index value rest)
  | arget {key word index} : index? word = some index →
      Arguments .arget [key, word] (.arget key index)
  | armget {key word rest index indices} :
      index? word = some index → rest.mapM index? = some indices →
      Arguments .armget (key :: word :: rest) (.armget key index indices)
  | argetrange {key first last start stop} :
      index? first = some start → index? last = some stop →
      Arguments .argetrange [key, first, last] (.argetrange key start stop)
  | ardel {key word rest index indices} :
      index? word = some index → rest.mapM index? = some indices →
      Arguments .ardel (key :: word :: rest) (.ardel key index indices)
  | ardelrange {key args start stop rest} :
      readPairs .ardelrange index? args = .ok ((start, stop) :: rest) →
      Arguments .ardelrange (key :: args) (.ardelrange key start stop rest)
  | arlen {key} : Arguments .arlen [key] (.arlen key)
  | arcount {key} : Arguments .arcount [key] (.arcount key)

end Grammar

inductive Parses : List Bytes → Data.Arrays.Command → Prop where
  | command {word args name request} : foldName word = name.token →
      Grammar.Arguments name args request → Parses (word :: args) request

end Silmaril.Servers.Redis.ArrayArgv
