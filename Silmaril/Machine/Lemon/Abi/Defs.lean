module

public import Silmaril.X86.Basic

/-! Word-sized call observations shared by the Lemon contracts. -/
@[expose] public section
namespace Silmaril.Machine.Lemon.Native

open Silmaril.X86 (Word)

/-- Low canonical Linux user addresses. Null is reserved for C failure results. -/
def userLimit : Nat := 2 ^ 47

/-- All arguments here are INTEGER-class register chunks. A chunk of an aggregate
can omit padding, as for the second eightbyte of SQLite's by-value Token. -/
inductive Arg where
  | word (value : Word)
  | int (value : BitVec 32)

end Silmaril.Machine.Lemon.Native
