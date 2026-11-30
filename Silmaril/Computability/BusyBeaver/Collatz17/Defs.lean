module

public import Silmaril.Computability.BusyBeaver.Cryptids.Defs

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.Collatz17

/-- Specialize the catalogue's decoded machine to its known finite dimensions. -/
def beeper : BeepingMachine (Fin 17) (Fin 2) :=
  let machine := (Cryptids.collatzBeeper.map fun ⟨p, m⟩ =>
    if hq : p.maxState + 1 = 17 then
      if hs : p.maxSymbol + 1 = 2 then some (hq ▸ hs ▸ m.machine) else none
    else none).join
  ⟨machine.getD ⟨fun _ _ => none⟩, 14⟩

def program : Program := ⟨16, 1, beeper.machine⟩

abbrev Cfg := Config (Fin 17) (Fin 2)

/-- The symbol at an absolute cell, independent of the head's position. -/
def cell (c : Cfg) (p : Int) : Fin 2 := c.tape.nth (p - c.head)

/-- The unary counter and active field, with the given positions erased. -/
def layout (n capacity : Int) (holes : List Int) (p : Int) : Fin 2 :=
  if ((-n ≤ p ∧ p < -1) ∨ (0 ≤ p ∧ p < capacity)) ∧ p ∉ holes then 1 else 0

/-- The full configuration C(n,v,K), with the head at cell zero in state A. -/
def C (n v K : Nat) (c : Cfg) : Prop :=
  c.state = 0 ∧ c.head = 0 ∧ ∀ p, cell c p = layout n K [(v : Int) - 1] p

/-- The number of beeps at attempt times 1 through `steps`. -/
def beepCountFrom (c : Cfg) : Nat → Nat
  | 0 => 0
  | steps + 1 => (beeper.beepAtFrom c (steps + 1)).toNat + beepCountFrom c steps

/-- A positive segment ending at the first return to A, with an exact count of exits from O. -/
structure FirstReturn (c : Cfg) (steps count : Nat) (d : Cfg) : Prop where
  positive : 0 < steps
  run : beeper.machine.runFrom steps c = some d
  atA : d.state = 0
  noEarlier : ∀ t, 0 < t → t < steps → ∀ e, beeper.machine.runFrom t c = some e → e.state ≠ 0
  beeps : beepCountFrom c steps = count

end Silmaril.Computability.BusyBeaver.Collatz17
