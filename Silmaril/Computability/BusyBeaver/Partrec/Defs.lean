module

public import Silmaril.Computability.BusyBeaver.Partrec.List.Defs
public import Mathlib.Computability.PartrecCode

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.PartrecCompiler

open Turing.ToPartrec (Code)

namespace Source

/-- Read a list argument into a singleton, using zero for a missing argument. -/
def get : Nat → Code
  | 0 => Code.head
  | n + 1 => (get n).comp .tail

/-- Evaluate the argument expressions against the same input, from left to right. -/
def pack : List Code → Code
  | [] => Code.nil
  | c :: cs => .cons c (pack cs)

def call (f : Code) (args : List Code) : Code := f.comp (pack args)

/-- Use a singleton test result, with zero selecting the second branch. -/
def branch (test yes no : Code) : Code :=
  (Code.case no (yes.comp .tail)).comp (.cons test Code.id)

/-- Repeat a body on a remaining count, an increasing index, an accumulator and a fixed argument.
The body receives the latter three values. -/
def loopBody (g : Code) : Code := .case
  (pack [Code.zero, get 1])
  (pack [Code.succ.comp Code.zero, get 0, Code.succ.comp (get 1),
    call g [get 1, get 2, get 3], get 3])

def loop (g : Code) : Code := .fix (loopBody g)

/-- Primitive recursion with inputs in the order count, fixed argument. -/
def recurse (f g : Code) : Code :=
  call (loop g) [get 0, Code.zero, call f [get 1], get 1]

def add : Code := recurse Code.head (Code.succ.comp (get 1))
def sub : Code := call (recurse Code.head (Code.pred.comp (get 1))) [get 1, get 0]
def mul : Code := recurse Code.zero (call add [get 1, get 2])

/-- Implement Mathlib's numerical pairing on a two-element list. -/
def pair : Code :=
  branch (call sub [get 1, get 0])
    (call add [call mul [get 1, get 1], get 0])
    (call add [call add [call mul [get 0, get 0], get 0], get 1])

/-- Find the first square of a successor above the input. -/
def squareTest : Code :=
  call sub [Code.succ.comp (get 1), call mul [Code.succ, Code.succ]]

def sqrt : Code := Code.rfind squareTest

/-- Implement Mathlib's unpairing and return both coordinates. -/
def unpair : Code :=
  let rem := call sub [get 0, call mul [get 1, get 1]]
  let finish := branch (call sub [get 1, get 0])
    (pack [get 0, get 1]) (pack [get 1, call sub [get 0, get 1]])
  (call finish [rem, get 1]).comp (pack [get 0, sqrt])

def recursionStep (g : Code) : Code := call g [call pair [get 2, call pair [get 0, get 1]]]

def searchTest (f : Code) : Code := call f [call pair [get 1, call add [get 0, get 2]]]

def search (f : Code) : Code := call add [Code.rfind (searchTest f), get 1]

end Source

open Source in
/-- Translate each numerical Partrec operation to the pinned list-code language.
On singleton inputs the result is a singleton when the source computation is defined. -/
def lower : Nat.Partrec.Code → Code
  | .zero => .comp .zero' .tail
  | .succ => .succ
  | .left => (get 0).comp unpair
  | .right => (get 1).comp unpair
  | .pair f g => call pair [lower f, lower g]
  | .comp f g => (lower f).comp (lower g)
  | .prec f g => (call (recurse (lower f) (recursionStep (lower g))) [get 1, get 0]).comp unpair
  | .rfind' f => (search (lower f)).comp unpair

/-- Compile the supplied numerical code on its supplied argument to a blank-start table. -/
def compile (input : Nat.Partrec.Code × Nat) : TableCode :=
  compileList (lower input.1) [input.2]

end Silmaril.Computability.BusyBeaver.PartrecCompiler
