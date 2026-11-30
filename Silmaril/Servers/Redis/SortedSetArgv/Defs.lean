module

public import Silmaril.Servers.Redis.Data.SortedSets.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.SortedSetArgv

open ListArgv (Keyword ascii signed?)

inductive Name where
  | zcard | zrem | zrank | zrevrank | zrange
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .zcard => ascii "ZCARD"
  | .zrem => ascii "ZREM"
  | .zrank => ascii "ZRANK"
  | .zrevrank => ascii "ZREVRANK"
  | .zrange => ascii "ZRANGE"

def name? (word : Bytes) : Option Name :=
  ([.zcard, .zrem, .zrank, .zrevrank, .zrange] : List Name).find? (fun name => word == name.token)

inductive Error where
  | wrongArity (name : Name)
  | rangeOptions
  | rangeInteger
  deriving DecidableEq, Repr

/-- Exact rank-range options and canonical signed LP64 operands. The option
check precedes index parsing, as in the pinned Redis rank handler. -/
def decodeRange (key start stop : Bytes) (options : List Bytes) : Except Error Data.SortedSets.Command := do
  let rev ← match options with
    | [] => .ok false
    | [word] => if Keyword word "REV" then .ok true else .error .rangeOptions
    | _ => .error .rangeOptions
  match signed? start, signed? stop with
  | some first, some last => return .zrange key (.rank first last) rev false
  | _, _ => throw .rangeInteger

def decodeArgs (name : Name) (args : List Bytes) : Except Error Data.SortedSets.Command :=
  match name, args with
  | .zcard, [key] => .ok (.zcard key)
  | .zrem, key :: member :: more => .ok (.zrem key member more)
  | .zrank, [key, member] => .ok (.zrank key member false)
  | .zrevrank, [key, member] => .ok (.zrevrank key member false)
  | .zrange, key :: start :: stop :: options => decodeRange key start stop options
  | _, _ => .error (.wrongArity name)

/-- Selected names own their rejections. Keys and members pass through as bytes. -/
def decode : List Bytes → Option (Except Error Data.SortedSets.Command)
  | [] => none
  | word :: args => (name? (foldName word)).map (fun name => decodeArgs name args)

namespace Grammar

inductive Reverse : List Bytes → Bool → Prop where
  | forward : Reverse [] false
  | reverse {word} : Keyword word "REV" → Reverse [word] true

inductive Arguments : Name → List Bytes → Data.SortedSets.Command → Prop where
  | zcard {key} : Arguments .zcard [key] (.zcard key)
  | zrem {key member more} : Arguments .zrem (key :: member :: more) (.zrem key member more)
  | zrank {key member} : Arguments .zrank [key, member] (.zrank key member false)
  | zrevrank {key member} : Arguments .zrevrank [key, member] (.zrevrank key member false)
  | zrange {key start stop first last options rev} :
      ListArgv.Grammar.Signed start first → ListArgv.Grammar.Signed stop last →
      Reverse options rev →
      Arguments .zrange (key :: start :: stop :: options) (.zrange key (.rank first last) rev false)

end Grammar

inductive Parses : List Bytes → Data.SortedSets.Command → Prop where
  | command {word args name request} : foldName word = name.token →
      Grammar.Arguments name args request → Parses (word :: args) request

end Silmaril.Servers.Redis.SortedSetArgv
