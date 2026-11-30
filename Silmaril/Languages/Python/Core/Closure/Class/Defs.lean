module

public import Silmaril.Languages.Python.Core.Closure.Defs

/-! # Ordinary linked class namespaces and construction -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Class

abbrev Fields := List (String × Core.Module.TupleDispatch.Element)

inductive Builder where
  | missing
  | stock
  | nonCallable
  | unsupported
  deriving DecidableEq, Repr

inductive Read (layout : Layout) where
  | literal (value : Core.Module.TupleDispatch.Element)
  | namespaceName (name : String)
  | capture (name : String) (slot : CaptureSlot layout)
  deriving Repr

structure Plan (layout : Layout) (operand : Type) where
  name : String
  base : Option operand
  assignments : List (String × Read layout)

def reserved (name : String) : Bool := name.startsWith "__"

def unboundFreeName (name : String) : RuntimeError :=
  .raisedInstance (.message .nameError (Core.Text.ofString
    s!"cannot access free variable '{name}' where it is not associated with a value in enclosing scope"))

def Read.eval {layout : Layout} (globals : String → Option Value) (heap : Heap)
    (frame : Frame layout) (fields : Fields) : Read layout → Except Failure Value
  | .literal value => .ok (Value.ofTupleElement value)
  | .namespaceName name =>
    match fields.lookup name with
    | some value => .ok (Value.ofTupleElement value)
    | none => (globals name).elim (.error (.defined (.nameError name))) .ok
  | .capture name slot =>
    match fields.lookup name with
    | some value => .ok (Value.ofTupleElement value)
    | none => heap.read (frame.captureCell slot) (unboundFreeName name)

def bindField (fields : Fields) (name : String) (value : Core.Module.TupleDispatch.Element) : Fields :=
  if (fields.lookup name).isSome then
    fields.map fun entry => if entry.1 = name then (name, value) else entry
  else fields ++ [(name, value)]

def runBody {layout : Layout} (globals : String → Option Value) (heap : Heap)
    (frame : Frame layout) (assignments : List (String × Read layout)) : Except Failure Fields :=
  assignments.foldlM (init := []) fun fields (name, read) => do
    let value ← read.eval globals heap frame fields
    let some scalar := value.tupleElement? | throw .unsupportedClass
    return bindField fields name scalar

def Heap.liveClass (heap : Heap) (definition : LinkedClass) : Bool :=
  match heap.lookup definition.identity with
  | some (some (.linkedClass stored)) => decide (stored = definition)
  | _ => false

def typeError (message : String) : RuntimeError :=
  .raisedInstance (.message .typeError (Core.Text.ofString message))

inductive Base where
  | object
  | linked (identity : CellId)
  | rejects (error : RuntimeError)

/-- Scalar non-type bases in this profile select a stock metaclass whose
three-argument call fails after the body. Other metaclasses are outside it. -/
def selectBase (heap : Heap) : Option Value → Except Failure Base
  | none | some .stockObjectClass => .ok .object
  | some (.linkedClass definition) =>
    if Heap.liveClass heap definition then .ok (.linked definition.identity) else .error .unsupportedClass
  | some .none => .ok (.rejects (typeError "NoneType takes no arguments"))
  | some (.int _) => .ok (.rejects (typeError "int expected at most 2 arguments, got 3"))
  | some (.bool _) => .ok (.rejects (typeError "bool expected at most 1 argument, got 3"))
  | some (.stockObject identity) =>
    if heap.hasStockObject identity then .ok (.rejects (typeError "object() takes no arguments"))
    else .error .unsupportedClass
  | _ => .error .unsupportedClass

/-- Evaluate the implicit module read and then the assignments. A rejected
metaclass call cannot publish the class. The body has a fresh namespace. -/
def build {layout : Layout} (globals : String → Option Value) (heap : Heap) (frame : Frame layout)
    (name : String) (base : Option Value) (assignments : List (String × Read layout)) :
    Except Failure LinkedClass := do
  let selected ← selectBase heap base
  let some value := globals "__name__" | throw (.defined (.nameError "__name__"))
  let .text moduleName := value | throw .unsupportedClass
  let fields ← runBody globals heap frame assignments
  match selected with
  | .rejects error => throw (.defined error)
  | .object => return ⟨⟨heap.next⟩, name, moduleName, none, fields⟩
  | .linked identity => return ⟨⟨heap.next⟩, name, moduleName, some identity, fields⟩

def instanceParts (heap : Heap) : Value →
    Except Failure (LinkedClass × Core.Module.Dictionary.Object × List Core.Module.Dictionary.Entry)
  | .linkedInstance instanceValue => do
    let some (some (.linkedInstance stored)) := heap.lookup instanceValue.identity
      | throw .unsupportedClass
    let some (some (.linkedClass definition)) := heap.lookup instanceValue.classId
      | throw .unsupportedClass
    unless stored = instanceValue && definition.identity = instanceValue.classId do
      throw .unsupportedClass
    let some entries := heap.dictionaryEntries? instanceValue.dictionary | throw .unsupportedClass
    return (definition, instanceValue.dictionary, entries)
  | _ => .error .unsupportedClass

def attributeKey (name : String) : Core.Module.Dictionary.Atom :=
  .text (Core.Text.ofString name)

def missingAttribute (name field : String) : Failure :=
  let typeName := String.fromUTF8Lossy (name.toUTF8.extract 0 100)
  .defined (.raisedInstance (.message .attributeError
    (Core.Text.ofString s!"'{typeName}' object has no attribute '{field}'")))

def instanceDictionary (heap : Heap) : Value → Except Failure Value
  | .stockObject identity =>
    if heap.hasStockObject identity then .error (missingAttribute "object" "__dict__")
    else .error .unsupportedClass
  | receiver => (instanceParts heap receiver).map fun (_, dictionary, _) => .dictionary dictionary

/-- Class namespace fallback follows only live, earlier class definitions. -/
def lookupField (heap : Heap) (field : String) : Nat → LinkedClass → Except Failure (Option Core.Module.Dictionary.Atom)
  | 0, _ => .error .unsupportedClass
  | fuel + 1, definition =>
    match definition.attributes.lookup field, definition.base with
    | some value, _ => .ok (some value)
    | none, none => .ok none
    | none, some base => do
      let some (some (.linkedClass parent)) := heap.lookup base | throw .unsupportedClass
      unless parent.identity = base && base.address < definition.identity.address do
        throw .unsupportedClass
      lookupField heap field fuel parent

def readAttribute (heap : Heap) (receiver : Value) (field : String) : Except Failure Value := do
  if reserved field then throw .unsupportedClass
  match receiver with
  | .stockObject identity =>
    if heap.hasStockObject identity then throw (missingAttribute "object" field)
    else throw .unsupportedClass
  | _ =>
    let (definition, _, entries) ← instanceParts heap receiver
    let value ← match Core.Module.Dictionary.lookup entries (attributeKey field) with
      | some value => pure (some value)
      | none => lookupField heap field heap.next definition
    (value.map Value.ofTupleElement).elim (.error (missingAttribute definition.name field)) .ok

/-- The source expression of a store precedes target evaluation. For item
targets the receiver precedes the key, including for deletion. -/
inductive Mutation (operand : Type) where
  | storeAttribute (receiver : operand) (field : String) (source : operand)
  | storeItem (receiver key source : operand)
  | deleteItem (receiver key : operand)

abbrev DictionaryUpdate := Core.Module.Dictionary.Object × List Core.Module.Dictionary.Entry

def storeAttribute (heap : Heap) (receiver : Value) (field : String)
    (source : Value) : Except Failure DictionaryUpdate := do
  if reserved field then throw .unsupportedClass
  match receiver with
  | .stockObject _ => throw (receiver.rejectStockAttributeStore heap field)
  | _ =>
    let (_, dictionary, entries) ← instanceParts heap receiver
    let some value := source.tupleElement? | throw .unsupportedDictionaryOperand
    return (dictionary, Core.Module.Dictionary.insert (attributeKey field, value) entries)

def itemTarget (heap : Heap) (receiver key : Value) :
    Except Failure (Core.Module.Dictionary.Object × List Core.Module.Dictionary.Entry × Core.Module.Dictionary.Atom) := do
  let .dictionary dictionary := receiver | throw .unsupportedDictionaryOperand
  let some entries := heap.dictionaryEntries? dictionary | throw .unsupportedDictionaryOperand
  let some atom := key.tupleElement? | throw .unsupportedDictionaryOperand
  return (dictionary, entries, atom)

def storeItem (heap : Heap) (receiver key source : Value) : Except Failure DictionaryUpdate := do
  let (dictionary, entries, atom) ← itemTarget heap receiver key
  let some value := source.tupleElement? | throw .unsupportedDictionaryOperand
  return (dictionary, Core.Module.Dictionary.insert (atom, value) entries)

def deleteItem (heap : Heap) (receiver key : Value) : Except Failure DictionaryUpdate := do
  let (dictionary, entries, atom) ← itemTarget heap receiver key
  let some remaining := Core.Module.Dictionary.erase entries atom | throw (.defined (.missingDictionaryKey atom))
  return (dictionary, remaining)

end Silmaril.Languages.Python.Core.Closure.Class
