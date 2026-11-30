module

public import Silmaril.Languages.Python.Core.Closure.Class.Defs

/-! # Stock tuple iterator protocol

A fresh iterator gets one heap slot. Its aliases carry the same address; the
slot holds the remaining exact tuple elements. Preparation checks the live
slot before reuse or advancement.
-/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Iterator

abbrev Elements := List Core.Module.TupleDispatch.Element

inductive Action where
  | allocate (items : Elements)
  | reuse (identity : CellId)
  | advance (identity : CellId) (first : Core.Module.TupleDispatch.Element) (rest : Elements)
  deriving DecidableEq, Repr

def remaining? (heap : Heap) (identity : CellId) : Option Elements :=
  match heap.lookup identity with
  | some (some (.tupleIteratorData items)) => some items
  | _ => none

def operationName : IteratorOperation → String
  | .iter => "iter"
  | .next => "next"

def nonIterableType? (heap : Heap) (value : Value) : Option String :=
  match value with
  | .int _ | .bool _ | .none | .float64 _ | .function _ | .exceptionInstance _ =>
    Class.valueTypeName heap value
  | .stockObject identity => if heap.hasStockObject identity then some "object" else none
  | _ => none

def nextAttribute : String := "__next__"

/-- Resolve the stock method wrapper against the receiver at lookup time. The
saved handle still selects the live cursor when the call later executes. -/
def bindNext (heap : Heap) (receiver : Value) : Except Failure Value :=
  match receiver with
  | .tupleIterator identity =>
    if (remaining? heap identity).isSome then .ok (.boundIteratorNext identity)
    else .error .unsupportedPreparedCall
  | value =>
    let exactType := match value with
      | .tuple _ | .tupleObject ⟨none, []⟩ => some "tuple"
      | .tupleObject descriptor => (heap.tupleWitness? descriptor).map fun _ => "tuple"
      | .text _ => some "str"
      | _ => nonIterableType? heap value
    exactType.elim (.error .unsupportedClass) (fun name => .error (Class.missingAttribute name nextAttribute))

def acquire (heap : Heap) (value : Value) : Except Failure Action :=
  match value with
  | .tuple items => .ok (.allocate items)
  | .tupleObject ⟨none, []⟩ => .ok (.allocate [])
  | .tupleObject descriptor =>
    if (heap.tupleWitness? descriptor).isSome then .ok (.allocate descriptor.contents)
    else .error .unsupportedPreparedCall
  | .tupleIterator identity =>
    if (remaining? heap identity).isSome then .ok (.reuse identity)
    else .error .unsupportedPreparedCall
  | value =>
    match nonIterableType? heap value with
    | some name => .error (.defined (Class.typeError s!"'{name}' object is not iterable"))
    | none => .error .unsupportedPreparedCall

def advance (heap : Heap) (value : Value) : Except Failure Action :=
  match value with
  | .tupleIterator identity =>
    match remaining? heap identity with
    | some (first :: rest) => .ok (.advance identity first rest)
    | some [] => .error (.defined (.raisedInstance (.empty .stopIteration)))
    | none => .error .unsupportedPreparedCall
  | value =>
    let typeName? := match value with
      | .tuple _ | .tupleObject ⟨none, []⟩ => some "tuple"
      | .tupleObject descriptor => (heap.tupleWitness? descriptor).map fun _ => "tuple"
      | _ => nonIterableType? heap value
    match typeName? with
    | some name => .error (.defined (Class.typeError s!"'{name}' object is not an iterator"))
    | none => .error .unsupportedPreparedCall

def prepareBoundNext (heap : Heap) (receiver : CellId) (arguments : List Value) : Except Failure Action :=
  if arguments.isEmpty then advance heap (.tupleIterator receiver)
  else .error (.defined (Class.typeError s!"expected 0 arguments, got {arguments.length}"))

/-- Check arity after operand preparation. The two-argument protocols are
outside this one-argument iterator profile. -/
def prepare (heap : Heap) (operation : IteratorOperation) (arguments : List Value) : Except Failure Action :=
  match arguments with
  | [value] => match operation with
    | .iter => acquire heap value
    | .next => advance heap value
  | [] => .error (.defined (Class.typeError s!"{operationName operation} expected at least 1 argument, got 0"))
  | [_, _] => .error .unsupportedPreparedCall
  | _ :: _ :: _ :: _ =>
    .error (.defined (Class.typeError s!"{operationName operation} expected at most 2 arguments, got {arguments.length}"))

end Silmaril.Languages.Python.Core.Closure.Iterator
