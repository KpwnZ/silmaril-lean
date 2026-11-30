module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Unit.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Compile.Defs
public import Silmaril.Logic.Institution.Borrowing
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Refinement.Ordered.Source.Institution.Compile

/-! # The executable compiler as an institution comorphism

The sentence map is the actual compact Unit compiler applied at both written
starts, followed by the quotient by native replay. Noninjective relabelling
can change the first matching worker selected by the compiler. The two
literal compilation paths replay, giving strict naturality in the target room.
The two rooms have the same compatible pointed models.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution.Compile

open CategoryTheory
open Silmaril.Logic.Institution (Room Inst)

theorem compile_map_replay (f : Bool → Bool) {K m : Nat} (t : Table K m) (i : Fin (K+1)) :
    Unit.Replays (Outline.compile (mapTable f t) i) (Unit.mapPresentation f (Outline.compile t i)) :=
  compile_map_replay_proof f t i

theorem translate_map (f : Bool → Bool) (s : Institution.Sentence) :
    translate (s.map f) = (translate s).map f :=
  congrArg₂ (Unit.Sentence.mk s.exits)
    (Quotient.sound (compile_map_replay f s.left s.left.start))
    (Quotient.sound (compile_map_replay f s.right s.right.start))

theorem satisfaction (M : Model) (s : Institution.Sentence) :
    Unit.Satisfies M (translate s) ↔ Institution.Satisfies M s :=
  compiled_satisfaction M s

theorem valid_iff (s : Institution.Sentence) : Unit.Valid (translate s) ↔ Institution.Valid s :=
  forall_congr' fun M => satisfaction M s

theorem literal_check (s : Institution.Sentence) : (literal s).check = check s := rfl

theorem check_iff_valid (s : Institution.Sentence) : (literal s).check = true ↔ Unit.Valid (translate s) :=
  (literal s).check_iff_valid

@[expose] def corridor : Institution.room ⟶ Unit.room where
  sen := translate
  mod := 𝟭 _
  sat M s := satisfaction M.as s

/-- Native replay makes executable compilation natural over all opcode maps. -/
@[expose] def comorphism : Inst.CoHom Institution.institution Unit.institution where
  Φ := 𝟭 _
  ρ :=
    { app := fun _ => corridor
      naturality := fun _ _ f => Room.hom_ext (funext (translate_map f)) rfl }

theorem comorphism_modelExpansive : comorphism.ModelExpansive :=
  fun _ M => ⟨M, rfl⟩

theorem entails_iff (S : Signature) (Γ : Set Institution.room.Sen) (s : Institution.Sentence) :
    Institution.room.Entails Γ s ↔ Unit.room.Entails (translate '' Γ) (translate s) :=
  comorphism.entails_iff comorphism_modelExpansive S Γ s

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source.Institution.Compile
