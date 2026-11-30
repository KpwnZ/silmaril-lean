module

public import Silmaril.Servers.Redis.Data.Legacy.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs
public import Silmaril.Servers.Redis.StringArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.FoundationArgv

/-- Foundation names whose argument shapes are absent from the legacy syntax. -/
inductive Name where
  | append | strlen | getrange | setrange | mget | mset
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .append => ListArgv.ascii "APPEND"
  | .strlen => ListArgv.ascii "STRLEN"
  | .getrange => ListArgv.ascii "GETRANGE"
  | .setrange => ListArgv.ascii "SETRANGE"
  | .mget => ListArgv.ascii "MGET"
  | .mset => ListArgv.ascii "MSET"

def name? (word : Bytes) : Option Name :=
  ([.append, .strlen, .getrange, .setrange, .mget, .mset] : List Name).find?
    (fun name => decide (word = name.token))

inductive Target where
  | legacy
  | foundation (name : Name)
  deriving DecidableEq, Repr

def plainSetArgs : List Bytes → Bool
  | [_, _] => true
  | _ => false

/-- Select GET, DEL, plain SET, and the six new byte-level names. LPUSH and LPOP
belong to the existing List route. All other SET shapes belong to StringArgv. -/
def select (word : Bytes) (args : List Bytes) : Option Target :=
  if word == CommandName.get.token || word == CommandName.del.token ||
      (word == CommandName.set.token && plainSetArgs args) then
    some .legacy
  else
    (name? word).map Target.foundation

inductive Error where
  | legacy (reason : Syntax.Error)
  | wrongArity (name : Name)
  | invalidInteger (name : Name)
  deriving DecidableEq, Repr

/-- Canonical decimal spellings admit mathematical integers. The handler checks
signed bounds, offsets and sizes in its existing order. -/
def readInteger (name : Name) (word : Bytes) : Except Error Int :=
  match ListArgv.decimal? word with
  | some value => .ok value
  | none => .error (.invalidInteger name)

def decodeArgs : Name → List Bytes → Except Error Data.Command
  | .append, [key, value] => .ok (.append key value)
  | .strlen, [key] => .ok (.strlen key)
  | .getrange, [key, first, last] => do
      return .getrange key (← readInteger .getrange first) (← readInteger .getrange last)
  | .setrange, [key, offset, value] => do
      return .setrange key (← readInteger .setrange offset) value
  | .mget, key :: more => .ok (.mget key more)
  | .mset, key :: value :: args =>
      match StringArgv.Internal.readPairs args [] with
      | some pairs => .ok (.mset key value pairs)
      | none => .error (.wrongArity .mset)
  | name, _ => .error (.wrongArity name)

/-- A selected route owns its rejection. Only an unselected argv falls through. -/
def decode : List Bytes → Option (Except Error Data.Command)
  | [] => none
  | word :: args =>
    match select (foldName word) args with
    | none => none
    | some .legacy =>
        some (((Syntax.parse (word :: args)).map Data.Legacy.embedCommand).mapError Error.legacy)
    | some (.foundation name) => some (decodeArgs name args)

namespace Grammar

open ListArgv.Grammar (Decimal)

inductive Arguments : Name → List Bytes → Data.Command → Prop where
  | append {key value} : Arguments .append [key, value] (.append key value)
  | strlen {key} : Arguments .strlen [key] (.strlen key)
  | getrange {key first last start stop} : Decimal first start → Decimal last stop →
      Arguments .getrange [key, first, last] (.getrange key start stop)
  | setrange {key word offset value} : Decimal word offset →
      Arguments .setrange [key, word, value] (.setrange key offset value)
  | mget {key more} : Arguments .mget (key :: more) (.mget key more)
  | mset {key value args pairs} : StringArgv.Grammar.Pairs args pairs →
      Arguments .mset (key :: value :: args) (.mset key value pairs)

end Grammar

inductive Parses : List Bytes → Data.Command → Prop where
  | legacy {word args command} : select (foldName word) args = some .legacy →
      Syntax.Parses (word :: args) command →
      Parses (word :: args) (Data.Legacy.embedCommand command)
  | foundation {word args name command} : foldName word = name.token →
      Grammar.Arguments name args command → Parses (word :: args) command

end Silmaril.Servers.Redis.FoundationArgv
