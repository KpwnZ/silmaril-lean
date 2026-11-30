module

public import Silmaril.Servers.Redis.Syntax.Defs
public import Init.Data.Ord.UInt

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Stream

/-- Redis orders stream IDs lexicographically by their unsigned 64-bit components. -/
structure ID where
  ms : UInt64
  seq : UInt64
  deriving DecidableEq, Repr

attribute [local instance] lexOrd

def ID.components (id : ID) : UInt64 × UInt64 := (id.ms, id.seq)

instance : Ord ID := ⟨compareOn ID.components⟩

instance : Std.TransOrd ID := inferInstanceAs (Std.TransCmp (compareOn ID.components))

instance : Std.LawfulEqOrd ID where
  eq_of_compare {a b} h := by
    have he : a.components = b.components := Std.LawfulEqOrd.eq_of_compare h
    cases a; cases b; cases he; rfl

def ID.min : ID := ⟨0, 0⟩

def ID.maxComponent : UInt64 := UInt64.ofNat (UInt64.size - 1)

def ID.max : ID := ⟨ID.maxComponent, ID.maxComponent⟩

def ID.token (id : ID) : String := s!"{id.ms}-{id.seq}"

/-- Fields and values remain in argument order, including repeated field names. -/
structure Entry where
  id : ID
  fieldValue : Bytes × Bytes
  more : List (Bytes × Bytes)
  deriving DecidableEq, Repr

def Entry.fields (entry : Entry) : List (Bytes × Bytes) := entry.fieldValue :: entry.more

/-- The live entries and the greatest generated ID, which survives deletion of entries. -/
structure Value where
  entries : List Entry
  lastGenerated : ID
  deriving DecidableEq, Repr

def Value.empty : Value := ⟨[], .min⟩

/-- Append after the handler has checked that the new ID is above the last-generated ID. -/
def Value.append (value : Value) (entry : Entry) : Value :=
  ⟨value.entries ++ [entry], entry.id⟩

def Value.erase (value : Value) (ids : List ID) : Value :=
  { value with entries := value.entries.filter fun entry => !(ids.contains entry.id) }

/-- Entries in an admitted stream are strictly ascending, above the reserved 0-0 ID,
and at or below its last-generated ID. The list can be empty at any last-generated ID. -/
def Value.Valid (value : Value) : Prop :=
  value.entries.Pairwise (fun a b => compare a.id b.id = .lt) ∧
  ∀ entry ∈ value.entries,
    compare ID.min entry.id = .lt ∧ (compare entry.id value.lastGenerated).isLE

end Silmaril.Servers.Redis.Data.Stream
