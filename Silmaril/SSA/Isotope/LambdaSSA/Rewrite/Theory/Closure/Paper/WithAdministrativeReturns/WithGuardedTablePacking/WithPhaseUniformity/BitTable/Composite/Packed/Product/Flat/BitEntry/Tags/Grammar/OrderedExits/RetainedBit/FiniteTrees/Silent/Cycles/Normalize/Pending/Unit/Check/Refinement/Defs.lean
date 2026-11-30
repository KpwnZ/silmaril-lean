module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Source.Defs

/-! # Directional inclusion of operand-sensitive outcomes -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement

variable {K L N M m : Nat}

/-- Left spin has no outcome obligation. Other action shapes are inspected
exactly as in the equality checker. -/
def inspect : Task N M m → Step N M
  | t@(.jump i, _) => if i = 0 then .done else classify t
  | t => classify t

/-- The action lifting of a relation on matched request rows. Spin
only needs to occur on the left. -/
inductive ActionRefines (R : Fin N → Fin M → Prop) : ResidualAction N m → ResidualAction M m → Prop
  | spin (right : ResidualAction M m) : ActionRefines R (.jump 0) right
  | exit (e : Fin m) (b : Bool) : ActionRefines R (.exit e b) (.exit e b)
  | request (i : Fin N) (j : Fin M) (rel : R i j) : ActionRefines R (.jump i.succ) (.jump j.succ)

def ActionSubset (g : UnitTable N m) (h : UnitTable M m)
    (a : ResidualAction N m) (b : ResidualAction M m) : Prop :=
  (action g.row a).outcomes ⊆ (action h.row b).outcomes

/-- Directional worklist comparison at both public input Bits. -/
def included (g : UnitTable N m) (h : UnitTable M m)
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) : Bool :=
  (searchWith inspect g h a b).isAccept

/-- A rejected comparison reports an observation present on the left. -/
def counterexample (g : UnitTable N m) (h : UnitTable M m)
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m) : Option (Witness m) :=
  match searchWith inspect g h a b with
  | .mismatch item => (peek g item.task.1).map (fun x => ⟨item.input,item.word,x,true⟩)
  | _ => none

def sourceIncluded (t : Table K m) (u : Table L m) : Bool :=
  let l := Outline.compile t t.start
  let r := Outline.compile u u.start
  included l.table r.table l.select r.select

def sourceCounterexample (t : Table K m) (u : Table L m) : Option (Witness m) :=
  let l := Outline.compile t t.start
  let r := Outline.compile u u.start
  counterexample l.table r.table l.select r.select

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement
