/-
Window.cells and UniversalLayout.readOutput adapt code from LeanTheory.
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Licensed under Apache-2.0. See NOTICES/lean-theory/LICENSE.
Modified for Silmaril's Life definitions and finite seed interface.
-/
module

public import Silmaril.Automata.CA.Life.Defs
public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Prod.Lex.Basic

/-! Finite inputs and observations for Conway Life. The bit windows and output ray follow the
Apache-2.0 LeanTheory development at 72c23d179c936f45f9674613b8604dc171f5de83. -/

@[expose] public section
namespace Silmaril.Automata.CA.Life

/-- The origin and finite sequence of bit rows of a population. -/
abbrev Window := Int × Int × List Nat

/-- Enumerate the cells with set bits. The least significant bit is the leftmost cell. -/
def Window.cells (window : Window) : Finset Cell :=
  let (x, y, rows) := window
  (Finset.range rows.length).biUnion fun i =>
    ((Finset.range (rows.getD i 0 + 1)).filter fun j => (rows.getD i 0).testBit j).image
      fun j => (x + Int.ofNat j, y + Int.ofNat i)

/-- The infinite configuration represented by a finite population. -/
def populationConfig (cells : Finset Cell) : Config Bool :=
  fun p => decide (p ∈ cells)

/-- Enumerate the finite population in lexicographic order for the sparse evaluator. -/
def populationPattern (cells : Finset Cell) : Pattern :=
  ((cells.image toLex).sort).map ofLex

/-- Fixed hardware, the input block's zero position, and the two observation sites. -/
structure UniversalLayout where
  stationary : Finset Cell
  inputBase : Cell
  haltCell : Cell
  outputBase : Cell

/-- Place a four-cell block at the paired code and input's displacement along the input ray. -/
def UniversalLayout.seed (layout : UniversalLayout) (code : Nat.Partrec.Code) (input : Nat) :
    Finset Cell :=
  let offset := Int.ofNat (Nat.pair (Encodable.encode code) input)
  layout.stationary ∪
    Window.cells (layout.inputBase.1 + offset, layout.inputBase.2 + offset, [3, 3])

/-- Observe the halt cell at an arbitrary generation on the whole plane. -/
def UniversalLayout.haltSignal (layout : UniversalLayout) (code : Nat.Partrec.Code)
    (input : Nat) : Prop :=
  ∃ t, rule.toRule.evolve t (populationConfig (layout.seed code input)) layout.haltCell = true

/-- Read the least live offset on the output ray, returning zero when the ray is empty. -/
def UniversalLayout.readOutput (layout : UniversalLayout) (cells : Finset Cell) : Nat :=
  let x := layout.outputBase.1
  let y := layout.outputBase.2
  let hits := (cells.filter fun p => p.1 - p.2 = x - y ∧ x ≤ p.1).image
    fun p => (p.1 - x).toNat
  if h : hits.Nonempty then hits.min' h else 0

end Silmaril.Automata.CA.Life
