module

public import Silmaril.Servers.Redis.Data.Strings.Defs
public import Silmaril.Servers.Redis.Wire.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.StringArgv

open Data.Strings (SetCondition SetOptions)

inductive Name where
  | getdel | setnx | msetnx | getset | getex | substr | set | incr | decr | incrby | decrby
  deriving DecidableEq, Repr

def Name.token (name : Name) : Bytes :=
  (match name with
    | .getdel => "GETDEL"
    | .setnx => "SETNX"
    | .msetnx => "MSETNX"
    | .getset => "GETSET"
    | .getex => "GETEX"
    | .substr => "SUBSTR"
    | .set => "SET"
    | .incr => "INCR"
    | .decr => "DECR"
    | .incrby => "INCRBY"
    | .decrby => "DECRBY").toUTF8.data.toList

inductive Error where
  | missingCommand
  | unsupportedCommand
  | wrongArity (name : Name)
  | plainSet
  | setOptions
  | getexOptions
  deriving DecidableEq, Repr

namespace Grammar

inductive Tag where
  | get | nx | xx | ifeq | ifne
  deriving DecidableEq

def Tag.token (tag : Tag) : Bytes :=
  (match tag with
    | .get => "GET"
    | .nx => "NX"
    | .xx => "XX"
    | .ifeq => "IFEQ"
    | .ifne => "IFNE").toUTF8.data.toList

inductive Modifier where
  | get
  | condition (test : SetCondition)

/-- One SET modifier consumes its keyword and, for byte comparisons, one opaque operand. -/
inductive ReadsModifier : List Bytes → Modifier → List Bytes → Prop where
  | get {word rest} : foldName word = Tag.get.token → ReadsModifier (word :: rest) .get rest
  | nx {word rest} : foldName word = Tag.nx.token →
      ReadsModifier (word :: rest) (.condition .nx) rest
  | xx {word rest} : foldName word = Tag.xx.token →
      ReadsModifier (word :: rest) (.condition .xx) rest
  | ifeq {word expected rest} : foldName word = Tag.ifeq.token →
      ReadsModifier (word :: expected :: rest) (.condition (.ifeq expected)) rest
  | ifne {word expected rest} : foldName word = Tag.ifne.token →
      ReadsModifier (word :: expected :: rest) (.condition (.ifne expected)) rest

/-- At most one condition and one GET, in either order, with at least one modifier. -/
inductive Options : List Bytes → SetOptions → Prop where
  | get {args} : ReadsModifier args .get [] → Options args (.get none)
  | condition {args test} : ReadsModifier args (.condition test) [] → Options args (.condition test)
  | getFirst {args rest test} : ReadsModifier args .get rest →
      ReadsModifier rest (.condition test) [] → Options args (.get (some test))
  | getLast {args rest test} : ReadsModifier args (.condition test) rest →
      ReadsModifier rest .get [] → Options args (.get (some test))

/-- MSETNX pairs preserve order and multiplicity. -/
inductive Pairs : List Bytes → List (Key × Bytes) → Prop where
  | nil : Pairs [] []
  | cons {key value args pairs} : Pairs args pairs → Pairs (key :: value :: args) ((key, value) :: pairs)

/-- Numeric operands are bytes at this boundary. Conversion and its error order
belong to the typed string handler. -/
inductive Arguments : Name → List Bytes → Data.Strings.Command → Prop where
  | getdel {key} : Arguments .getdel [key] (.getdel key)
  | setnx {key value} : Arguments .setnx [key, value] (.setnx key value)
  | msetnx {key value args pairs} : Pairs args pairs →
      Arguments .msetnx (key :: value :: args) (.msetnx key value pairs)
  | getset {key value} : Arguments .getset [key, value] (.getset key value)
  | getex {key} : Arguments .getex [key] (.getex key)
  | substr {key start stop} : Arguments .substr [key, start, stop] (.substr key start stop)
  | set {key value args options} : Options args options →
      Arguments .set (key :: value :: args) (.set key value options)
  | incr {key} : Arguments .incr [key] (.incr key)
  | decr {key} : Arguments .decr [key] (.decr key)
  | incrby {key delta} : Arguments .incrby [key, delta] (.incrby key delta)
  | decrby {key delta} : Arguments .decrby [key, delta] (.decrby key delta)

end Grammar

/-- Byte argv for the expiry-free typed string profile. -/
inductive Parses : List Bytes → Data.Strings.Command → Prop where
  | command {word name args request} : foldName word = name.token →
      Grammar.Arguments name args request → Parses (word :: args) request

namespace Internal

open Grammar (Tag Modifier)

def name? (word : Bytes) : Option Name :=
  ([.getdel, .setnx, .msetnx, .getset, .getex, .substr, .set, .incr, .decr, .incrby, .decrby] :
    List Name).find? (fun name => decide (word = name.token))

def tag? (word : Bytes) : Option Tag :=
  ([.get, .nx, .xx, .ifeq, .ifne] : List Tag).find? (fun tag => decide (foldName word = tag.token))

def readModifier : List Bytes → Option (Modifier × List Bytes)
  | [] => none
  | word :: rest =>
    match tag? word with
    | some .get => some (.get, rest)
    | some .nx => some (.condition .nx, rest)
    | some .xx => some (.condition .xx, rest)
    | some .ifeq => rest.head?.map fun expected => (.condition (.ifeq expected), rest.drop 1)
    | some .ifne => rest.head?.map fun expected => (.condition (.ifne expected), rest.drop 1)
    | none => none

def readOptions (args : List Bytes) : Option SetOptions :=
  match readModifier args with
  | some (.get, []) => some (.get none)
  | some (.condition test, []) => some (.condition test)
  | some (.get, rest) =>
    match readModifier rest with
    | some (.condition test, []) => some (.get (some test))
    | _ => none
  | some (.condition test, rest) =>
    match readModifier rest with
    | some (.get, []) => some (.get (some test))
    | _ => none
  | none => none

def readPairs : List Bytes → List (Key × Bytes) → Option (List (Key × Bytes))
  | [], reversed => some reversed.reverse
  | key :: value :: args, reversed => readPairs args ((key, value) :: reversed)
  | [_], _ => none

def decodeArgs : Name → List Bytes → Except Error Data.Strings.Command
  | .getdel, [key] => .ok (.getdel key)
  | .setnx, [key, value] => .ok (.setnx key value)
  | .msetnx, key :: value :: args =>
    match readPairs args [] with
    | some pairs => .ok (.msetnx key value pairs)
    | none => .error (.wrongArity .msetnx)
  | .getset, [key, value] => .ok (.getset key value)
  | .getex, [key] => .ok (.getex key)
  | .getex, _ :: _ :: _ => .error .getexOptions
  | .substr, [key, start, stop] => .ok (.substr key start stop)
  | .set, [_, _] => .error .plainSet
  | .set, key :: value :: word :: args =>
    match readOptions (word :: args) with
    | some options => .ok (.set key value options)
    | none => .error .setOptions
  | .incr, [key] => .ok (.incr key)
  | .decr, [key] => .ok (.decr key)
  | .incrby, [key, delta] => .ok (.incrby key delta)
  | .decrby, [key, delta] => .ok (.decrby key delta)
  | name, _ => .error (.wrongArity name)

end Internal

/-- Decode one already framed argv without inspecting the store or converting payload bytes. -/
def decode : List Bytes → Except Error Data.Strings.Command
  | [] => .error .missingCommand
  | word :: args =>
    match Internal.name? (foldName word) with
    | none => .error .unsupportedCommand
    | some name => Internal.decodeArgs name args

inductive Event where
  | executed (request : Data.Strings.Command) (response : Data.Response)
  | rejected (reason : Error)
  deriving Repr

abbrev FrameResult := Except (Resp.FramingError × Bytes) (Event × Bytes)

/-- A framing failure retains the full buffer. Successful framing consumes exactly
one frame, including on argv rejection or handler error. -/
def driveFrame (store : Data.Store) (bytes : Bytes) : FrameResult × Data.Store :=
  match Wire.readFrame bytes with
  | .error reason => (.error (reason, bytes), store)
  | .ok (argv, rest) =>
    match decode argv with
    | .error reason => (.ok (.rejected reason, rest), store)
    | .ok request =>
      let (reply, next) := Data.Strings.step store request
      (.ok (.executed request reply, rest), next)

end Silmaril.Servers.Redis.StringArgv

end
