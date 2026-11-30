module

public import Silmaril.Servers.Redis.Data.Hash.Counted.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.HashArgv

open ListArgv (ascii Keyword)
open Data.Hash (Field)
open Data.Hash.Counted (Condition)

abbrev Request := Sum Data.Hash.Command Data.Hash.Counted.Command
abbrev Response := Except Data.Error Data.Hash.ReplySpec

inductive Name where
  | hset | hmset | hsetnx | hget | hmget | hexists | hdel | hlen | hstrlen | hgetall | hkeys | hvals
  | hgetdel | hsetex | hgetex | hincrby | hrandfield
  deriving DecidableEq, Repr

def Name.spelling : Name → String
  | .hset => "HSET"
  | .hmset => "HMSET"
  | .hsetnx => "HSETNX"
  | .hget => "HGET"
  | .hmget => "HMGET"
  | .hexists => "HEXISTS"
  | .hdel => "HDEL"
  | .hlen => "HLEN"
  | .hstrlen => "HSTRLEN"
  | .hgetall => "HGETALL"
  | .hkeys => "HKEYS"
  | .hvals => "HVALS"
  | .hgetdel => "HGETDEL"
  | .hsetex => "HSETEX"
  | .hgetex => "HGETEX"
  | .hincrby => "HINCRBY"
  | .hrandfield => "HRANDFIELD"

def name? (word : Bytes) : Option Name :=
  ([.hset, .hmset, .hsetnx, .hget, .hmget, .hexists, .hdel, .hlen, .hstrlen, .hgetall, .hkeys, .hvals,
    .hgetdel, .hsetex, .hgetex, .hincrby, .hrandfield] : List Name).find?
      (fun name => decide (word = ascii name.spelling))

inductive Error where
  | missingCommand
  | unsupportedCommand
  | unsupportedForm (name : Name)
  | wrongArity (name : Name)
  | expectedFields (name : Name)
  | invalidCount (name : Name)
  | countMismatch (name : Name)
  | duplicateFields
  | duplicateCondition
  | duplicateKeepTTL
  | unknownOption (word : Bytes)
  deriving DecidableEq, Repr

structure SetOptions where
  condition : Condition := .unconditional
  keepTTL : Bool := false
  deriving DecidableEq, Repr

def noOptions : SetOptions := {}

def flatten (fields : List Field) : List Bytes :=
  fields.flatMap fun (field, value) => [field, value]

def getDelCountMax : Int := ListArgv.longMax
def setExCountMax : Int := 2147483647
def getExCountMax : Int := 2147483647

namespace Grammar

/-- The HGETEX FIELDS marker and HRANDFIELD WITHVALUES flag use `strcasecmp`
in Redis OSS 8.12.0. Field names and numeric arguments retain all their bytes. -/
def CStringKeyword (word : Bytes) (upper : String) : Prop :=
  Keyword (word.takeWhile (· != 0)) upper

instance (word : Bytes) (upper : String) : Decidable (CStringKeyword word upper) :=
  inferInstanceAs (Decidable (Keyword (word.takeWhile (· != 0)) upper))

/-- A count declares the number of fields or bindings, including repeats. -/
def Count (max : Int) (word : Bytes) (n : Nat) : Prop :=
  ListArgv.Grammar.Signed word (n : Int) ∧ 1 ≤ n ∧ (n : Int) ≤ max

/-- A run of HSETEX options ends at FIELDS or at the end of argv. The same
condition and KEEPTTL slots are threaded through both runs. -/
inductive Options : SetOptions → List Bytes → SetOptions → List Bytes → Prop where
  | nil {opts} : Options opts [] opts []
  | fields {opts tag args} : Keyword tag "FIELDS" → Options opts (tag :: args) opts (tag :: args)
  | fnx {opts tag args final rest} : Keyword tag "FNX" → opts.condition = .unconditional →
      Options { opts with condition := .fnx } args final rest →
      Options opts (tag :: args) final rest
  | fxx {opts tag args final rest} : Keyword tag "FXX" → opts.condition = .unconditional →
      Options { opts with condition := .fxx } args final rest →
      Options opts (tag :: args) final rest
  | keepTTL {opts tag args final rest} : Keyword tag "KEEPTTL" → opts.keepTTL = false →
      Options { opts with keepTTL := true } args final rest →
      Options opts (tag :: args) final rest

inductive SetFields : List Bytes → List Field → List Bytes → Prop where
  | block {tag word first more rest} :
      Keyword tag "FIELDS" → Count setExCountMax word (first :: more).length →
      SetFields (tag :: word :: (flatten (first :: more) ++ rest)) (first :: more) rest

inductive SetArgs : List Bytes → SetOptions → List Field → Prop where
  | fields {args before block after opts fields} :
      Options noOptions args before block → SetFields block fields after →
      Options before after opts [] → SetArgs args opts fields

inductive Arguments : Name → List Bytes → Request → Prop where
  | hset {key field value more} :
      Arguments .hset (key :: field :: value :: flatten more) (.inl (.hset key (field, value) more))
  | hmset {key field value more} :
      Arguments .hmset (key :: field :: value :: flatten more) (.inl (.hmset key (field, value) more))
  | hsetnx {key field value} : Arguments .hsetnx [key, field, value] (.inl (.hsetnx key field value))
  | hget {key field} : Arguments .hget [key, field] (.inl (.hget key field))
  | hmget {key field more} : Arguments .hmget (key :: field :: more) (.inl (.hmget key field more))
  | hexists {key field} : Arguments .hexists [key, field] (.inl (.hexists key field))
  | hdel {key field more} : Arguments .hdel (key :: field :: more) (.inl (.hdel key field more))
  | hlen {key} : Arguments .hlen [key] (.inl (.hlen key))
  | hstrlen {key field} : Arguments .hstrlen [key, field] (.inl (.hstrlen key field))
  | hgetall {key} : Arguments .hgetall [key] (.inl (.hgetall key))
  | hkeys {key} : Arguments .hkeys [key] (.inl (.hkeys key))
  | hvals {key} : Arguments .hvals [key] (.inl (.hvals key))
  | hgetdel {key tag word field more} :
      Keyword tag "FIELDS" → Count getDelCountMax word (field :: more).length →
      Arguments .hgetdel (key :: tag :: word :: field :: more) (.inr (.hgetdel key field more))
  | hsetex {key args opts first more} :
      4 ≤ args.length → SetArgs args opts (first :: more) →
      Arguments .hsetex (key :: args) (.inr (.hsetex key opts.condition opts.keepTTL first more))
  | hgetex {key tag word field more} :
      CStringKeyword tag "FIELDS" → Count getExCountMax word (field :: more).length →
      Arguments .hgetex (key :: tag :: word :: field :: more) (.inr (.hgetex key field more))
  | hincrby {key field increment} :
      Arguments .hincrby [key, field, increment] (.inl (.hincrby key field increment))
  | hrandfield {key} : Arguments .hrandfield [key] (.inl (.hrandfield key))
  | hrandfieldCount {key count} :
      Arguments .hrandfield [key, count] (.inl (.hrandfieldCount key count false))
  | hrandfieldValues {key count flag} : CStringKeyword flag "WITHVALUES" →
      Arguments .hrandfield [key, count, flag] (.inl (.hrandfieldCount key count true))

end Grammar

inductive Parses : List Bytes → Request → Prop where
  | command {word name args request} : Keyword word name.spelling →
      Grammar.Arguments name args request → Parses (word :: args) request

def readCount (name : Name) (max : Int) (word : Bytes) : Except Error Nat :=
  match ListArgv.signed? word with
  | some n => if 1 ≤ n ∧ n ≤ max then .ok n.toNat else .error (.invalidCount name)
  | none => .error (.invalidCount name)

def takePairs : Nat → List Bytes → Option (List Field × List Bytes)
  | 0, args => some ([], args)
  | n + 1, field :: value :: args =>
    (takePairs n args).map fun (fields, rest) => ((field, value) :: fields, rest)
  | _ + 1, _ => none

def readBindings (name : Name) (args : List Bytes) : Except Error (List Field) :=
  match takePairs (args.length / 2) args with
  | some (fields, []) => .ok fields
  | _ => .error (.wrongArity name)

/-- Read options only outside the counted field/value block. -/
def readOptions (opts : SetOptions) : List Bytes → Except Error (SetOptions × List Bytes)
  | [] => .ok (opts, [])
  | tag :: args =>
    if Keyword tag "FIELDS" then .ok (opts, tag :: args)
    else if Keyword tag "FNX" then
      if opts.condition = .unconditional then readOptions { opts with condition := .fnx } args
      else .error .duplicateCondition
    else if Keyword tag "FXX" then
      if opts.condition = .unconditional then readOptions { opts with condition := .fxx } args
      else .error .duplicateCondition
    else if Keyword tag "KEEPTTL" then
      if opts.keepTTL = false then readOptions { opts with keepTTL := true } args
      else .error .duplicateKeepTTL
    else if Keyword tag "EX" ∨ Keyword tag "PX" ∨ Keyword tag "EXAT" ∨ Keyword tag "PXAT" then
      .error (.unsupportedForm .hsetex)
    else .error (.unknownOption tag)

def readSetFields : List Bytes → Except Error (Field × List Field × List Bytes)
  | [] => .error (.expectedFields .hsetex)
  | [_] => .error (.wrongArity .hsetex)
  | tag :: word :: args =>
    if Keyword tag "FIELDS" then do
      let count ← readCount .hsetex setExCountMax word
      match takePairs count args with
      | some (first :: more, rest) => .ok (first, more, rest)
      | _ => .error (.countMismatch .hsetex)
    else .error (.expectedFields .hsetex)

def readSetArgs (args : List Bytes) : Except Error (SetOptions × Field × List Field) := do
  let (before, block) ← readOptions noOptions args
  let (first, more, after) ← readSetFields block
  let (opts, remaining) ← readOptions before after
  if remaining = [] then .ok (opts, first, more) else .error .duplicateFields

def readGetDel (key tag word field : Bytes) (more : List Bytes) : Except Error Request :=
  if Keyword tag "FIELDS" then do
    let count ← readCount .hgetdel getDelCountMax word
    if count = (field :: more).length then .ok (.inr (.hgetdel key field more))
    else .error (.countMismatch .hgetdel)
  else .error (.expectedFields .hgetdel)

def readGetEx (key tag word field : Bytes) (more : List Bytes) : Except Error Request :=
  if Grammar.CStringKeyword tag "FIELDS" then do
    let count ← readCount .hgetex getExCountMax word
    if count = (field :: more).length then .ok (.inr (.hgetex key field more))
    else .error (.countMismatch .hgetex)
  else .error (.expectedFields .hgetex)

/-- Numeric tokens for HINCRBY and HRANDFIELD stay opaque here. Their handlers
validate the tokens before key lookup, including for queued calls. -/
def decodeArgs : Name → List Bytes → Except Error Request
  | .hset, key :: field :: value :: rest => do
    return .inl (.hset key (field, value) (← readBindings .hset rest))
  | .hmset, key :: field :: value :: rest => do
    return .inl (.hmset key (field, value) (← readBindings .hmset rest))
  | .hsetnx, [key, field, value] => .ok (.inl (.hsetnx key field value))
  | .hget, [key, field] => .ok (.inl (.hget key field))
  | .hmget, key :: field :: more => .ok (.inl (.hmget key field more))
  | .hexists, [key, field] => .ok (.inl (.hexists key field))
  | .hdel, key :: field :: more => .ok (.inl (.hdel key field more))
  | .hlen, [key] => .ok (.inl (.hlen key))
  | .hstrlen, [key, field] => .ok (.inl (.hstrlen key field))
  | .hgetall, [key] => .ok (.inl (.hgetall key))
  | .hkeys, [key] => .ok (.inl (.hkeys key))
  | .hvals, [key] => .ok (.inl (.hvals key))
  | .hgetdel, key :: tag :: word :: field :: more => readGetDel key tag word field more
  | .hsetex, key :: args => do
    if ¬ 4 ≤ args.length then throw (.wrongArity .hsetex)
    let (opts, first, more) ← readSetArgs args
    return .inr (.hsetex key opts.condition opts.keepTTL first more)
  | .hgetex, key :: tag :: word :: field :: more => readGetEx key tag word field more
  | .hincrby, [key, field, increment] => .ok (.inl (.hincrby key field increment))
  | .hrandfield, [key] => .ok (.inl (.hrandfield key))
  | .hrandfield, [key, count] => .ok (.inl (.hrandfieldCount key count false))
  | .hrandfield, [key, count, flag] =>
    if Grammar.CStringKeyword flag "WITHVALUES" then .ok (.inl (.hrandfieldCount key count true))
    else .error (.unsupportedForm .hrandfield)
  | name, _ => .error (.wrongArity name)

/-- Decode only the standalone expiry-free hash argv profile. -/
def decode : List Bytes → Except Error Request
  | [] => .error .missingCommand
  | word :: args =>
    match name? (foldName word) with
    | none => .error .unsupportedCommand
    | some name => decodeArgs name args

/-- Preserve the basic handler's reply specification, including unordered reads.
Counted handlers return exact replies. Both handlers leave the store on error. -/
def step (store : Data.Store) : Request → Response × Data.Store
  | .inl command =>
    match Data.Hash.execute store command with
    | .error reason => (.error reason, store)
    | .ok (reply, next) => (.ok reply, next)
  | .inr command =>
    let (reply, next) := Data.Hash.Counted.step store command
    (reply.map Data.Hash.ReplySpec.exact, next)

inductive Event where
  | executed (operation : State.Op Request Response)
  | rejected (reason : Error)
  deriving Repr

abbrev FrameResult := Except (Resp.FramingError × Bytes) (Event × Bytes)

/-- Consume one complete shared Wire frame. A framing error retains the entire input. -/
def driveFrame (store : Data.Store) (id : Nat) (bytes : Bytes) : FrameResult × Data.Store :=
  match Wire.readFrame bytes with
  | .error reason => (.error (reason, bytes), store)
  | .ok (argv, rest) =>
    match decode argv with
    | .error reason => (.ok (.rejected reason, rest), store)
    | .ok request =>
      let (reply, next) := step store request
      (.ok (.executed ⟨id, request, reply⟩, rest), next)

end Silmaril.Servers.Redis.HashArgv
