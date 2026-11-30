module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Thms
import Mathlib.Logic.Equiv.Fin.Basic

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {N M m : Nat}

private abbrev Active (rows : Fin (N+1) → FlatRow N m) :=
  {i : Fin (N+1) // ∃ op q next, rows i = .request op q next}

private def place {rows : Fin (N+1) → FlatRow N m} (index : Active rows ≃ Fin M) :
    Fin (M+1) → Fin (N+1) :=
  Fin.cases 0 (fun j => (index.symm j).val)

private theorem lift_target {rows : Fin (N+1) → FlatRow N m} (index : Active rows ≃ Fin M)
    {a : ResidualAction N m} (h : Target rows a) :
    ∃ b : ResidualAction M m, b.map (place index) = a := by
  cases a with
  | exit e b => exact ⟨.exit e b,rfl⟩
  | jump j =>
    rcases h with rfl | live
    · exact ⟨.jump 0,rfl⟩
    · refine ⟨.jump (index ⟨j,live⟩).succ, ?_⟩
      simp [ResidualAction.map, place]

private theorem transfer_map (f : Fin (M+1) → Fin (N+1)) (a : ResidualAction M m) :
    mapTransfer f (ResidualAction.toTransfer a) = ResidualAction.toTransfer (a.map f) := by
  cases a <;> rfl

private def fields : FlatRow N m → Bool × Bool × (Bool → Bool → ResidualAction N m)
  | .terminal a => (false, false, fun _ _ => a)
  | .request op q k => (op, q, k)

/-- Keep the canonical spin and all request rows. The positional
inclusion into the allocated graph commutes on each retained row,
so unreachable terminal slots require no additional rewrite law. -/
theorem trim_proof (rows : Fin (N+1) → FlatRow N m) (a : Bool → ResidualAction N m)
    (spin : rows 0 = .terminal (.jump 0)) (entry : ∀ b, Target rows (a b))
    (closed : ∀ j op q k, rows j = .request op q k → ∀ tag pl, Target rows (k tag pl)) :
    ∃ (k : Nat) (g : UnitTable k m) (b : Bool → ResidualAction k m),
      WithPhaseUniformity.Eqv false [Bit] (selectedUnitCFG (fun j => (rows j).plan) a) (g.enter b) (Bits m) := by
  classical
  let _ : Finite (Active rows) := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype (Active rows) := Fintype.ofFinite _
  let index := Fintype.equivFin (Active rows)
  let slot (j : Fin (Fintype.card (Active rows))) := (index.symm j).val
  let row (j : Fin (Fintype.card (Active rows))) := fields (rows (slot j))
  have targets (j : Fin (Fintype.card (Active rows))) (tag pl : Bool) :
      Target rows ((row j).2.2 tag pl) := by
    obtain ⟨op,q,k,eq⟩ := (index.symm j).property
    change rows (slot j) = .request op q k at eq
    simpa only [row, eq, fields] using closed (slot j) op q k eq tag pl
  let next j tag pl := Classical.choose (lift_target index (targets j tag pl))
  let g : UnitTable (Fintype.card (Active rows)) m :=
    ⟨fun j => (row j).1, fun j => (row j).2.1, next⟩
  let b (q : Bool) := Classical.choose (lift_target index (entry q))
  refine ⟨_,g,b,(selected_map_replay (place index) g.row (fun j => (rows j).plan) ?_ b a ?_).symm⟩
  · intro j
    induction j using Fin.cases with
    | zero =>
      change .stop (.jump 0 false) = (rows 0).plan
      rw [spin]
      rfl
    | succ j =>
      obtain ⟨op,q,k,eq⟩ := (index.symm j).property
      change rows (slot j) = .request op q k at eq
      have nextAt (tag pl : Bool) : (next j tag pl).map (place index) = k tag pl := by
        have mapped := Classical.choose_spec (lift_target index (targets j tag pl))
        simpa only [next, row, eq, fields] using mapped
      change mapPlan (mapTransfer (place index)) (g.requestRow j) = (rows (slot j)).plan
      simp only [UnitTable.requestRow, g, row, eq, fields, FlatRow.plan, mapPlan, transfer_map, nextAt]
  · intro q
    exact Classical.choose_spec (lift_target index (entry q))

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline
