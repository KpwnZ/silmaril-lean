module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution


variable {K m n : Nat}

private theorem literal_map (f : Bool → Bool) (b : Bool) :
    (literal b).mapInstr (opcodeMap f) = literal b := by
  cases b <;> rfl

private theorem query_map (f : Bool → Bool) (q : Bool → Bool) :
    (queryTerm q).mapInstr (opcodeMap f) = queryTerm q := by
  simp only [queryTerm, Tm.mapInstr, literal_map]

theorem written_map_proof (f : Bool → Bool) (p : Program K m n) (history : History n) :
    (mapProgram f p).written history = (p.written history).mapInstr (opcodeMap f) := by
  induction p with
  | stop action =>
    simp only [mapProgram, Program.written, payloadCase, transfer, Region.mapInstr, Tm.mapInstr, literal_map]
  | ask op q l r il ir =>
    simp only [mapProgram, Program.written, Region.mapInstr, Tm.mapInstr, opcodeMap, query_map,
      Region.mapInstr_renameVars, il, ir]

theorem enter_map_proof (f : Bool → Bool) (t : Table K m) (i : Fin (K+1)) :
    (mapTable f t).enter i = (t.enter i).mapInstr (opcodeMap f) := by
  simp only [Table.enter, Region.mapInstr, Tm.mapInstr]
  congr 1
  funext j
  exact written_map_proof f (t.program j) emptyHistory

private theorem program_id (p : Program K m n) : mapProgram id p = p := by
  induction p <;> simp [mapProgram, *]

private theorem program_comp (f g : Bool → Bool) (p : Program K m n) :
    mapProgram (g ∘ f) p = mapProgram g (mapProgram f p) := by
  induction p <;> simp [mapProgram, *]

theorem sentence_map_id_proof (s : Sentence) : s.map id = s := by
  cases s
  simp only [Sentence.map, mapTable, program_id]

theorem sentence_map_comp_proof (f g : Bool → Bool) (s : Sentence) :
    s.map (g ∘ f) = (s.map f).map g := by
  cases s
  simp only [Sentence.map, mapTable, program_comp]

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution
