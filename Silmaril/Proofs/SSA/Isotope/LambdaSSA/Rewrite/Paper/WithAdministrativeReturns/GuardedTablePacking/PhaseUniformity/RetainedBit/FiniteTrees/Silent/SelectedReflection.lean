module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.SelectedExecution
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Entry
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Nested.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.ExitPacking.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Readback.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent

open CategoryTheory CategoryTheory.Limits
open Paper.TypeCategory (ofType ofRegion)
open OrderedExits (Bits ResultTy)
open NTable.OrderedReflection (prefixObserve)
open TwoExitPoll (encodeBit)
open SplitReplay (U injectBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit)

set_option backward.isDefEq.respectTransparency false

variable {N M m : Nat}
local notation "Q" => WithPhaseUniformity.Step (τ := Ty Empty) (Φ := Instr) false
local notation "Proj" => WithPhaseUniformity.projection (τ := Ty Empty) (Φ := Instr) false

private theorem repack_selected (g : ResidualGraph N m) (a : Bool → ResidualAction N m) :
    WithPhaseUniformity.Eqv false [Bit] (selectedCFG g a).packExits (selectedReadback g a).val [ResultTy m] := by
  let read := selectedReadback g a
  have base := WithGuardedTablePacking.retraction false (fun _ => U) (selectedEntry_typed a) g.block_typed
  have dec : ValueBranches [Bit] (read.val.lsubst (fun _ => unpackExits (Bits m))) (Bits m) :=
    read.property.lsubst (unpackExits_valueFamily [Bit] (Bits m))
  have packed := (WithPhaseUniformity.ofTablePacking false base).lsubstPost (selectedCFG_typed g a) dec
    (fun _ _ hi => (packExits_valueFamily [Bit] (Bits m) hi).hasType)
  exact packed.trans (.paper (.cfgEta (.native read.property.pack_unpackExits)))

/-- Reflection at the decoded CFG and equality of its packed
readback arrows are interchangeable in the same quotient. -/
private theorem selected_arrow_iff (g : ResidualGraph N m) (h : ResidualGraph M m)
    (a : Bool → ResidualAction N m) (c : Bool → ResidualAction M m) :
    (Proj).map (ofRegion (selectedReadback g a).property) =
      (Proj).map (ofRegion (selectedReadback h c).property) ↔
      WithPhaseUniformity.Eqv false [Bit] (selectedCFG g a) (selectedCFG h c) (Bits m) := by
  have left := (Paper.Extension.Singleton.ofRegion_eq_iff Q
    (selectedCFG_typed g a).packExits (selectedReadback g a).property).2 (repack_selected g a)
  have right := (Paper.Extension.Singleton.ofRegion_eq_iff Q
    (selectedCFG_typed h c).packExits (selectedReadback h c).property).2 (repack_selected h c)
  change Paper.Extension.Singleton.ofRegion Q (selectedReadback g a).property =
    Paper.Extension.Singleton.ofRegion Q (selectedReadback h c).property ↔ _
  rw [← left, ← right]
  exact Paper.Extension.Singleton.ofRegion_packExits_eq_iff Q (selectedCFG_typed g a) (selectedCFG_typed h c)

private theorem same_return {e f : Fin m} {p q : Bool}
    (h : (e.val, encodeBit (bit p)) = (f.val, encodeBit (bit q))) :
    e = f ∧ p = q := by
  refine ⟨Fin.ext (congrArg Prod.fst h), ?_⟩
  have hx := congrArg Prod.snd h
  cases p <;> cases q <;> first | rfl | cases hx

private theorem leg_eq_of_prefix {g : ResidualGraph N m} {h : ResidualGraph M m}
    {a : Bool → ResidualAction N m} {c : Bool → ResidualAction M m} (b : Bool)
    (obs : prefixObserve (selectedCFG g a) b = prefixObserve (selectedCFG h c) b) :
    (Proj).map (rightLeg g (a b)) = (Proj).map (rightLeg h (c b)) := by
  cases ha : a b with
  | exit e p =>
    cases hc : c b with
    | exit f q =>
      have got := (selected_empty_success_proof g a b (e.val, encodeBit (bit p))).2 ⟨e,p,ha,rfl⟩
      rw [obs] at got
      obtain ⟨f',q',other,same⟩ := (selected_empty_success_proof h c b _).1 got
      rw [hc] at other
      cases other
      obtain ⟨rfl,rfl⟩ := same_return same
      rfl
    | jump j =>
      have pending := (selected_pending_proof h c b (h.opcode j)).2 ⟨j,hc,rfl⟩
      rw [← obs] at pending
      obtain ⟨k,bad,_⟩ := (selected_pending_proof g a b _).1 pending
      rw [ha] at bad
      cases bad
  | jump i =>
    cases hc : c b with
    | exit f q =>
      have pending := (selected_pending_proof g a b (g.opcode i)).2 ⟨i,ha,rfl⟩
      rw [obs] at pending
      obtain ⟨k,bad,_⟩ := (selected_pending_proof h c b _).1 pending
      rw [hc] at bad
      cases bad
    | jump j =>
      let left : Bool → ResidualAction N m := fun _ => .jump i
      let right : Bool → ResidualAction M m := fun _ => .jump j
      have eq (q : Bool) :
          prefixObserve (g.enter (fun _ => i)) q = prefixObserve (h.enter (fun _ => j)) q := by
        change prefixObserve (selectedCFG g left) q = prefixObserve (selectedCFG h right) q
        have l := selected_prefix_constant_proof g a b q
        have r := selected_prefix_constant_proof h c b q
        rw [ha] at l
        rw [hc] at r
        exact l.symm.trans (obs.trans r)
      have replay := Nested.residual_prefix_replay rfl rfl eq
      have packed := (selected_arrow_iff g h left right).2 replay
      have leg := congrArg ((Proj).map (injectBit false) ≫ ·) packed
      rw [← (Proj).map_comp, ← (Proj).map_comp, literal_selected_entry, literal_selected_entry] at leg
      exact leg

theorem selected_seed_replay_proof {g : ResidualGraph N m} {h : ResidualGraph M m}
    {a : Bool → ResidualAction N m} {c : Bool → ResidualAction M m} (b : Bool)
    (obs : prefixObserve (selectedCFG g a) b = prefixObserve (selectedCFG h c) b) :
    WithPhaseUniformity.Eqv false [Bit] (selectedCFG g (fun _ => a b)) (selectedCFG h (fun _ => c b)) (Bits m) := by
  apply (selected_arrow_iff _ _ _ _).1
  apply lifted_entry_ext
  intro q
  rw [literal_selected_entry, literal_selected_entry]
  exact leg_eq_of_prefix b obs

theorem selected_replay_proof {g : ResidualGraph N m} {h : ResidualGraph M m}
    {a : Bool → ResidualAction N m} {c : Bool → ResidualAction M m}
    (obs : ∀ b, prefixObserve (selectedCFG g a) b = prefixObserve (selectedCFG h c) b) :
    WithPhaseUniformity.Eqv false [Bit] (selectedCFG g a) (selectedCFG h c) (Bits m) := by
  apply (selected_arrow_iff _ _ _ _).1
  apply lifted_entry_ext
  intro b
  rw [literal_selected_entry, literal_selected_entry]
  exact leg_eq_of_prefix b (obs b)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent
