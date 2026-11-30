module

public import Silmaril.Servers.Redis.Data.HyperLogLog.Defs
public import Silmaril.Servers.Redis.ListArgv.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.HllArgv

/-- Match the whole command token after ASCII case folding. -/
def token : Bytes := ListArgv.ascii "PFADD"

inductive Error where
  | wrongArity
  deriving DecidableEq, Repr

/-- The key and each element are opaque bytes. The inherited frame grammars
bound request size. PFADD adds no separate argument-count cap. -/
def decodeArgs : List Bytes → Except Error Data.HyperLogLog.Command
  | [] => .error .wrongArity
  | key :: elements => .ok (.pfadd key elements)

/-- A selected PFADD with missing key is an argv rejection. -/
def decode : List Bytes → Option (Except Error Data.HyperLogLog.Command)
  | word :: args => if foldName word = token then some (decodeArgs args) else none
  | [] => none

inductive Parses : List Bytes → Data.HyperLogLog.Command → Prop where
  | pfadd {word key elements} : foldName word = token →
      Parses (word :: key :: elements) (.pfadd key elements)

end Silmaril.Servers.Redis.HllArgv
