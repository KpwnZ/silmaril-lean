module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Outline.Trim.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline.Trim

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {N M m : Nat}

private theorem active_mem {rows : Fin (N+1) → FlatRow N m} {j : Fin (N+1)} :
    j ∈ active rows ↔ ∃ op q next, rows j = .request op q next := by
  simp only [active, List.mem_filter, List.mem_ofFn, id_eq]
  cases rows j <;> simp [FlatRow.isRequest]

theorem lift_map_proof {rows : Fin (N+1) → FlatRow N m} {a : ResidualAction N m}
    (h : Target rows a) : (lift rows a).map (place rows) = a := by
  cases a with
  | exit e b => rfl
  | jump j =>
    by_cases zero : j = 0
    · subst j
      simp [lift, ResidualAction.map, place]
    · have mem := active_mem.2 (h.resolve_left zero)
      have lt := List.idxOf_lt_length_iff.2 mem
      rw [lift, ite_eq_right zero, dite_eq_left mem]
      change ResidualAction.jump ((active rows)[(active rows).idxOf j]) = .jump j
      rw [List.getElem_idxOf lt]

private theorem transfer_map (f : Fin (M+1) → Fin (N+1)) (a : ResidualAction M m) :
    mapTransfer f (ResidualAction.toTransfer a) = ResidualAction.toTransfer (a.map f) := by
  cases a <;> rfl

theorem row_map_proof (rows : Fin (N+1) → FlatRow N m)
    (spin : rows 0 = .terminal (.jump 0))
    (closed : ∀ j op q k, rows j = .request op q k → ∀ tag pl, Target rows (k tag pl))
    (i : Fin ((active rows).length+1)) :
    mapPlan (mapTransfer (place rows)) ((table rows).row i) = (rows (place rows i)).plan := by
  induction i using Fin.cases with
  | zero =>
    change .stop (.jump 0 false) = (rows 0).plan
    rw [spin]
    rfl
  | succ i =>
    have mem := List.get_mem (active rows) i
    obtain ⟨op,q,k,eq⟩ := active_mem.1 mem
    have nextAt (tag pl : Bool) : (lift rows (k tag pl)).map (place rows) = k tag pl :=
      lift_map_proof (closed _ _ _ _ eq tag pl)
    change mapPlan (mapTransfer (place rows)) ((table rows).requestRow i) =
      (rows ((active rows).get i)).plan
    simp only [UnitTable.requestRow, table, eq, fields, FlatRow.plan, mapPlan, transfer_map, nextAt]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Outline.Trim
