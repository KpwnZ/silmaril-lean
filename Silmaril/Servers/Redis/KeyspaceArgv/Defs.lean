module

public import Silmaril.Servers.Redis.Data.Keyspace.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.KeyspaceArgv

inductive Name where
  | exists | type | rename | renamenx | copy | unlink | touch
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .exists => ListArgv.ascii "EXISTS"
  | .type => ListArgv.ascii "TYPE"
  | .rename => ListArgv.ascii "RENAME"
  | .renamenx => ListArgv.ascii "RENAMENX"
  | .copy => ListArgv.ascii "COPY"
  | .unlink => ListArgv.ascii "UNLINK"
  | .touch => ListArgv.ascii "TOUCH"

def name? (word : Bytes) : Option Name :=
  ([.exists, .type, .rename, .renamenx, .copy, .unlink, .touch] : List Name).find?
    (fun name => decide (word = name.token))

inductive Error where
  | wrongArity (name : Name)
  | copyOptions
  deriving DecidableEq, Repr

def replaceToken : Bytes := ListArgv.ascii "REPLACE"

def decodeArgs : Name → List Bytes → Except Error Data.Keyspace.Command
  | .exists, key :: more => .ok (.exists key more)
  | .type, [key] => .ok (.type key)
  | .rename, [source, destination] => .ok (.rename source destination)
  | .renamenx, [source, destination] => .ok (.renamenx source destination)
  | .copy, [source, destination] => .ok (.copy source destination false)
  | .copy, source :: destination :: options =>
    match options with
    | [word] =>
      if foldName word = replaceToken then .ok (.copy source destination true)
      else .error .copyOptions
    | _ => .error .copyOptions
  | .unlink, key :: more => .ok (.unlink key more)
  | .touch, key :: more => .ok (.touch key more)
  | name, _ => .error (.wrongArity name)

/-- Only the name and the optional COPY flag are folded. Keys are opaque bytes. -/
def decode : List Bytes → Option (Except Error Data.Keyspace.Command)
  | [] => none
  | word :: args => (name? (foldName word)).map (fun name => decodeArgs name args)

namespace Grammar

inductive Arguments : Name → List Bytes → Data.Keyspace.Command → Prop where
  | exists {key more} : Arguments .exists (key :: more) (.exists key more)
  | type {key} : Arguments .type [key] (.type key)
  | rename {source destination} :
      Arguments .rename [source, destination] (.rename source destination)
  | renamenx {source destination} :
      Arguments .renamenx [source, destination] (.renamenx source destination)
  | copy {source destination} :
      Arguments .copy [source, destination] (.copy source destination false)
  | copyReplace {source destination word} : foldName word = replaceToken →
      Arguments .copy [source, destination, word] (.copy source destination true)
  | unlink {key more} : Arguments .unlink (key :: more) (.unlink key more)
  | touch {key more} : Arguments .touch (key :: more) (.touch key more)

end Grammar

inductive Parses : List Bytes → Data.Keyspace.Command → Prop where
  | command {word args name request} : foldName word = name.token →
      Grammar.Arguments name args request → Parses (word :: args) request

end Silmaril.Servers.Redis.KeyspaceArgv
