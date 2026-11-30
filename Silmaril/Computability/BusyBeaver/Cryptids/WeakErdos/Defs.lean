module

public import Silmaril.Computability.BusyBeaver.Cryptids.Defs

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.Cryptids.WeakErdos

/-- The four-state literal in state order A–D and read-symbol order 0–3. -/
def marked : Machine (Fin 4) (Fin 4) :=
  let rows : Vector (Vector (Option (Instruction (Fin 4) (Fin 4))) 4) 4 := #v[
    #v[some ⟨1, .right, 1⟩, some ⟨3, .right, 0⟩, some ⟨2, .right, 0⟩, some ⟨1, .right, 1⟩],
    #v[some ⟨0, .left, 2⟩, some ⟨2, .right, 1⟩, some ⟨1, .right, 0⟩, some ⟨3, .right, 1⟩],
    #v[some ⟨0, .right, 1⟩, some ⟨1, .left, 2⟩, some ⟨2, .left, 3⟩, some ⟨3, .left, 2⟩],
    #v[some ⟨0, .right, 1⟩, some ⟨1, .left, 3⟩, some ⟨2, .left, 3⟩, some ⟨3, .left, 3⟩]]
  ⟨fun q a => (rows.get q).get a⟩

/-- The five-state literal in state order A–E. The exit observation is from D. -/
def companion : BeepingMachine (Fin 5) (Fin 4) :=
  let rows : Vector (Vector (Option (Instruction (Fin 5) (Fin 4))) 4) 5 := #v[
    #v[some ⟨1, .right, 1⟩, some ⟨3, .right, 0⟩, some ⟨2, .right, 0⟩, some ⟨1, .right, 1⟩],
    #v[some ⟨0, .left, 2⟩, some ⟨2, .right, 1⟩, some ⟨1, .right, 0⟩, some ⟨3, .right, 1⟩],
    #v[some ⟨0, .left, 3⟩, some ⟨1, .left, 2⟩, some ⟨2, .left, 4⟩, some ⟨3, .left, 2⟩],
    #v[some ⟨0, .right, 4⟩, none, none, none],
    #v[some ⟨0, .right, 1⟩, some ⟨1, .left, 4⟩, some ⟨2, .left, 4⟩, some ⟨3, .left, 4⟩]]
  ⟨⟨fun q a => (rows.get q).get a⟩, 3⟩

/-- Send A, B, C, D to A, B, C, E. -/
def embedState (q : Fin 4) : Fin 5 := if q = 3 then 4 else q.castLE (by decide)

/-- Rename the state and preserve the tape and head. -/
def embed (c : Config (Fin 4) (Fin 4)) : Config (Fin 5) (Fin 4) :=
  ⟨embedState c.state, c.head, c.tape⟩

/-- The marked attempt occurs in C scanning a blank. -/
def isMarked (c : Config (Fin 4) (Fin 4)) : Bool := c.state == 2 && c.tape.head == 0

/-- One-based attempt observation for the four-state literal. -/
def markedBeep : Nat → Bool := beepOnCell marked Machine.initial 2 0

/-- Companion attempts completed at the boundary after `n` marked-machine attempts. -/
def companionTime : Nat → Nat
  | 0 => 0
  | n + 1 => companionTime n + if markedBeep (n + 1) then 3 else 1

end Silmaril.Computability.BusyBeaver.Cryptids.WeakErdos
