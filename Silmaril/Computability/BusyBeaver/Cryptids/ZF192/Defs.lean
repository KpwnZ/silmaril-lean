module

public import Silmaril.Computability.BusyBeaver.Cryptids.Published.Defs
public import Silmaril.Computability.BusyBeaver.Cryptids.ZF192.BinaryTape

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.Cryptids.ZF192

/-- The indexed table for the upstream rows. `render_table` certifies the wiki-linked text. -/
def table : IndexedTable 192 2 :=
  let decode : BinaryTape.Row → Option (NamedInstruction 192 2) :=
    Option.map fun (write, right, target) =>
      ⟨if write then 1 else 0, if right then .right else .left,
        if h : target < 192 then some ⟨target, h⟩ else none⟩
  ⟨Vector.ofFn fun q =>
    let row := BinaryTape.literalRows.getD q.val (none, none)
    #v[decode row.1, decode row.2]⟩

/-- Blank start for the physical view, whose terminal state is `none`. -/
def physicalStart : Config (Option (Fin 192)) (Fin 2) :=
  NamedTable.workingConfig Machine.initial

/-- Recover the attempted-halt configuration while the physical run is in a working state. -/
def working (c : Config (Option (Fin 192)) (Fin 2)) : Option (Config (Fin 192) (Fin 2)) :=
  c.state.map fun q => ⟨q, c.head, c.tape⟩

/-- The physical terminal label is 192 in the upstream source. -/
def stateLabel (q : Option (Fin 192)) : Nat := (q.map Fin.val).getD 192

/-- Decode the native binary symbol, with zero as blank. -/
def bit (a : Fin 2) : Bool := a.val == 1

/-- Encode a physical transition in the source's (write, move-right, target) order. -/
def encodeInstruction (i : Instruction (Option (Fin 192)) (Fin 2)) : Bool × Bool × Nat :=
  (bit i.write, i.move == .right, stateLabel i.target)

/-- Express a half-tape as an upstream list with trailing blanks removed. -/
def encodeSide (side : Turing.ListBlank (Fin 2)) : List Bool :=
  side.liftOn (fun cells => BinaryTape.trim (cells.map bit)) (by
    rintro l _ ⟨n, rfl⟩
    simp [bit, BinaryTape.trim_append_zeros])

/-- The upstream interpreter stores the whole tape relative to the head.
Its right side includes the scanned cell. -/
def encode (c : Config (Option (Fin 192)) (Fin 2)) : BinaryTape.Conf :=
  ⟨stateLabel c.state, encodeSide c.tape.left, encodeSide c.tape.right₀⟩

end Silmaril.Computability.BusyBeaver.Cryptids.ZF192
