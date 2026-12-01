module

public import Silmaril.Servers.Redis.Data.Legacy.Defs
public import Silmaril.Servers.Redis.Data.SortedSets.Defs
public import Silmaril.Servers.Redis.Lifetime.Expiry.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.ClockedStore

open Lifetime (Millis ExpiryCheck maxMillis)
open Lifetime.Expiry (Setter Query Guard OptionError)

/-- A key deadline belongs to a retained value, including when that value is overdue. -/
structure Entry where
  value : Data.Value
  deadline : Option Millis := none
  deriving DecidableEq, Repr

structure Database where
  now : Millis
  entries : Key → Option Entry

/-- The retained data, including values past their deadlines. -/
def Database.store (db : Database) : Data.Store := fun key => (db.entries key).map Entry.value

def Database.deadline (db : Database) (key : Key) : Option Millis :=
  (db.entries key).bind Entry.deadline

def Database.ofStore (now : Millis) (store : Data.Store) : Database :=
  ⟨now, fun key => (store key).map fun value => ⟨value, none⟩⟩

/-- A pointwise view of lookup visibility at the current snapshot. -/
def Database.visible (db : Database) (key : Key) : Option Entry :=
  (db.entries key).filter fun entry => !Lifetime.deadlineExpired entry.deadline .lookup db.now

def Database.logicalStore (db : Database) : Data.Store :=
  fun key => (db.visible key).map Entry.value

/-- Move the snapshot forward without visiting any keys. -/
def Database.advance (db : Database) (now : Millis) : Database :=
  if db.now.val ≤ now.val then { db with now := now } else db

def Database.write (db : Database) (key : Key) (entry : Option Entry) : Database :=
  { db with entries := fun k => if k = key then entry else db.entries k }

def Database.cleanup (db : Database) (check : ExpiryCheck) (key : Key) : Database :=
  db.write key ((db.entries key).filter fun entry =>
    !Lifetime.deadlineExpired entry.deadline check db.now)

/-- A reply-free active sample of a supplied key at the current snapshot. -/
def Database.sample (db : Database) (key : Key) : Database := db.cleanup .active key

/-- The single-key data handlers with an admitted LP64 request. GETRANGE and SETRANGE
carry decoded integers before the signed-64-bit and offset checks. -/
inductive ValueCommand where
  | get
  | set (value : Bytes)
  | lpush (value : Bytes) (more : List Bytes)
  | lpop
  | append (suffix : Bytes)
  | getrange (start stop : Int)
  | setrange (offset : Int) (value : Bytes)
  deriving DecidableEq, Repr

def ValueCommand.toData (key : Key) : ValueCommand → Data.Command
  | .get => .get key
  | .set value => .set key value
  | .lpush value more => .lpush key value more
  | .lpop => .lpop key
  | .append suffix => .append key suffix
  | .getrange start stop => .getrange key start stop
  | .setrange offset value => .setrange key offset value

/-- Whether the handler reaches lookup. A string growth check requires the lookup first. -/
def ValueCommand.reachesLookup : ValueCommand → Bool
  | .getrange start stop => (checkInteger start).isOk && (checkInteger stop).isOk
  | .setrange offset _ => (checkInteger offset).isOk && decide (0 ≤ offset)
  | _ => true

def ValueCommand.clearsDeadline : ValueCommand → Bool
  | .set _ => true
  | _ => false

/-- ZCOUNT takes bounds after Redis's parser, including open and infinite endpoints. -/
inductive SortedCommand where
  | zscore (member : Bytes)
  | zmscore (member : Bytes) (more : List Bytes)
  | zcount (lower upper : SortedSets.ScoreBound)
  | zrem (member : Bytes) (more : List Bytes)
  deriving DecidableEq, Repr

def SortedCommand.toSorted (key : Key) : SortedCommand → SortedSets.Command
  | .zscore member => .zscore key member
  | .zmscore member more => .zmscore key member more
  | .zcount lower upper => .zcount key lower upper
  | .zrem member more => .zrem key member more

inductive Operation where
  | value (command : ValueCommand)
  | sorted (command : SortedCommand)
  | setExpiry (setter : Setter) (argument : Bytes) (options : List Bytes)
  | query (query : Query)
  | persist
  deriving DecidableEq, Repr

inductive Command where
  | at (key : Key) (operation : Operation)
  | del (key : Key) (more : List Key)
  deriving DecidableEq, Repr

def Command.keys : Command → List Key
  | .at key _ => [key]
  | .del key more => key :: more

/-- Handler errors use `Data.Error`. Expiry-only errors and the first unsupported option's
C-string spelling preserve the diagnostics of `Lifetime.Expiry`. -/
inductive Error where
  | data (reason : Data.Error)
  | integerOutOfRange
  | invalidExpireTime
  | option (reason : OptionError)
  deriving DecidableEq, Repr

abbrev Response := Except Error Data.Reply

def Database.replaceValue (db : Database) (key : Key) (value : Option Data.Value)
    (clear : Bool) : Database :=
  db.write key (value.map fun value => ⟨value, if clear then none else db.deadline key⟩)

/-- Lazy expiry and explicit deletion both erase the visited entry. Only a live
entry, determined by the lookup cutoff, contributes to the count. -/
def deleteVisit (state : Nat × Database) (key : Key) : Nat × Database :=
  (state.1 + (if (state.2.visible key).isSome then 1 else 0), state.2.write key none)

/-- Each argument is processed against the result of the preceding visit. -/
def deleteKeys (db : Database) (keys : List Key) : Nat × Database :=
  keys.foldl deleteVisit (0, db)

def applyHandler (db : Database) (key : Key) (clear : Bool)
    (result : Data.Response × Data.Store) : Response × Database :=
  (result.1.mapError .data, db.replaceValue key (result.2 key) clear)

def stepValue (limits : Limits) (db : Database) (key : Key)
    (command : ValueCommand) : Response × Database :=
  if command.reachesLookup then
    let current := db.cleanup .lookup key
    applyHandler current key command.clearsDeadline
      (Data.step limits current.store (command.toData key))
  else
    ((Data.step limits db.store (command.toData key)).1.mapError .data, db)

def stepSorted (db : Database) (key : Key) (command : SortedCommand) : Response × Database :=
  let current := db.cleanup .lookup key
  applyHandler current key false (SortedSets.step current.store (command.toSorted key))

def applyExpiry (db : Database) (key : Key) (when : Int) (guard : Guard) : Response × Database :=
  if h : when.toNat ≤ maxMillis then
    let db := db.cleanup .lookup key
    match db.entries key with
    | none => (.ok (.integer 0), db)
    | some entry =>
      if guard.allows when entry.deadline then
        let next := if when ≤ (db.now.val : Int) then none
          else some { entry with deadline := some ⟨when.toNat, h⟩ }
        (.ok (.integer 1), db.write key next)
      else (.ok (.integer 0), db)
  else (.error .invalidExpireTime, db)

def setExpiry (db : Database) (key : Key) (setter : Setter) (argument : Bytes)
    (options : List Bytes) : Response × Database :=
  match Lifetime.Expiry.parseOptions options with
  | .error error => (.error (.option error), db)
  | .ok guard =>
    match Lifetime.parseMilliseconds argument with
    | none => (.error .integerOutOfRange, db)
    | some argument =>
      match setter.milliseconds argument with
      | none => (.error .invalidExpireTime, db)
      | some milliseconds => applyExpiry db key (setter.base db.now + milliseconds) guard

def queryExpiry (db : Database) (key : Key) (absolute : Bool)
    (format : Nat → Nat) : Response × Database :=
  let db := db.cleanup .lookup key
  let value : Int := match db.entries key with
    | none => -2
    | some ⟨_, none⟩ => -1
    | some ⟨_, some deadline⟩ => format (if absolute then deadline.val else deadline.val - db.now.val)
  (.ok (.integer value), db)

def persist (db : Database) (key : Key) : Response × Database :=
  let db := db.cleanup .lookup key
  match db.entries key with
  | some ⟨value, some _⟩ => (.ok (.integer 1), db.write key (some ⟨value, none⟩))
  | _ => (.ok (.integer 0), db)

/-- Standalone primary, single database, one fixed snapshot per command. Arguments,
counts and values are admitted by the LP64 data profiles, with ordinary client string
limits, no resource failure, eviction or external mutation. ZREM's count fits its C `int`
by the admitted argv size. Scores use the existing binary64 observation modulo zero sign. -/
def step (limits : Limits) (db : Database) : Command → Response × Database
  | .at key (.value command) => stepValue limits db key command
  | .at key (.sorted command) => stepSorted db key command
  | .at key (.setExpiry setter argument options) => setExpiry db key setter argument options
  | .at key (.query query) =>
    match query with
    | .ttl => queryExpiry db key false Lifetime.Expiry.roundSeconds
    | .pttl => queryExpiry db key false id
    | .expiretime => queryExpiry db key true Lifetime.Expiry.roundSeconds
    | .pexpiretime => queryExpiry db key true id
  | .at key .persist => persist db key
  | .del key more =>
    let (count, next) := deleteKeys db (key :: more)
    (.ok (.integer count), next)

def embedLifetime (db : Lifetime.Database) : Database :=
  ⟨db.now, fun key => (db.entries key).map fun entry => ⟨Legacy.embedValue entry.value, entry.deadline⟩⟩

def Command.ofCore : Redis.Command → Command
  | .get key => .at key (.value .get)
  | .set key value => .at key (.value (.set value))
  | .del key more => .del key more
  | .lpush key value more => .at key (.value (.lpush value more))
  | .lpop key => .at key (.value .lpop)

def Command.ofExpiry : Lifetime.Expiry.Command → Command
  | .core command => ofCore command
  | .setExpiry setter key argument options => .at key (.setExpiry setter argument options)
  | .query query key => .at key (.query query)
  | .persist key => .at key .persist

def Command.ofLifetime (command : Lifetime.Command) : Command :=
  ofExpiry (Lifetime.Expiry.Command.ofLifetime command)

def embedLifetimeReply : Lifetime.Reply → Response
  | .ok => .ok .ok
  | .null => .ok .null
  | .bulk bytes => .ok (.bulk bytes)
  | .integer count => .ok (.integer count)
  | .error .wrongType => .error (.data .wrongType)
  | .error .integerOutOfRange => .error .integerOutOfRange
  | .error .invalidExpireTime => .error .invalidExpireTime

def embedExpiryReply : Lifetime.Expiry.Reply → Response
  | .ok reply => embedLifetimeReply reply
  | .error error => .error (.option error)

end Silmaril.Servers.Redis.Data.ClockedStore

end
