module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Nested.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Complete.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K N m : Nat}

private def liftAction : ResidualAction N m → OrderedExits.Leaf (N+1) m × Bool
  | .jump j => (.jump j.succ,false)
  | .exit e b => (.exit e,b)

private def coverState (seeds : Bool → Fin (N+1)) (s : State (N+1)) : Fin (N+1) :=
  Fin.cases (seeds s.2) id s.1

/-- Wrap the two public entries of a Unit graph in one original
retained-Bit header. Feedback targets the remaining headers and
has no use for their incoming Bit. The wrapper requires a shared
entry opcode, although its entry queries and transitions may differ. -/
def cover (g : ResidualGraph N m) (seeds : Bool → Fin (N+1)) : RetainedBit.Table (N+1) m where
  start := 0
  label i := g.opcode (coverState seeds (i,false))
  query i q := g.query (coverState seeds (i,q))
  action i q tag pl := liftAction (g.action (coverState seeds (i,q)) tag pl)

private theorem action_map (seeds : Bool → Fin (N+1)) (a : ResidualAction N m) :
    (residualAction (liftAction a)).map (coverState seeds ∘ residualState) = a := by
  cases a with
  | exit e b => rfl
  | jump j => simp [liftAction, residualAction, ResidualAction.map, coverState]

private theorem opcode_seeds (g : ResidualGraph N m) (seeds : Bool → Fin (N+1))
    (h : g.opcode (seeds false) = g.opcode (seeds true)) (s : State (N+1)) :
    g.opcode (coverState seeds (s.1,false)) = g.opcode (coverState seeds s) := by
  rcases s with ⟨i,q⟩
  refine Fin.cases ?_ (fun _ => rfl) i
  cases q
  · rfl
  · exact h

private theorem cover_map (g : ResidualGraph N m) (seeds : Bool → Fin (N+1))
    (h : g.opcode (seeds false) = g.opcode (seeds true)) :
    ResidualMap (cover g seeds).residualGraph g (coverState seeds ∘ residualState) :=
  ⟨fun j => opcode_seeds g seeds h (residualState j), fun _ => rfl,
    fun j tag pl => action_map seeds (g.action (coverState seeds (residualState j)) tag pl)⟩

theorem cover_replay (g : ResidualGraph N m) (seeds : Bool → Fin (N+1))
    (h : g.opcode (seeds false) = g.opcode (seeds true)) :
    WithPhaseUniformity.Eqv false [Bit] (cover g seeds).source (g.enter seeds) (Bits m) := by
  have split := WithPhaseUniformity.ofTablePacking false ((cover g seeds).split_replay (cover g seeds).start)
  rw [RetainedBit.Table.split_eq_residual] at split
  exact split.trans ((cover_map g seeds h).replay _ seeds (fun q => by
    simp only [Function.comp_apply, residualState_index]
    rfl))

theorem entry_opcode (t : Table K m) (i : Fin (K+1)) (q : Bool) :
    t.residual.opcode (rootEntry i q) = t.label i := by
  simp only [Table.residual, rootEntry, caseRow_root, residualState_index]

theorem residual_prefix_replay_proof {M : Nat}
    {g : ResidualGraph N m} {h : ResidualGraph M m}
    {a : Bool → Fin (N+1)} {b : Bool → Fin (M+1)}
    (ag : g.opcode (a false) = g.opcode (a true)) (bh : h.opcode (b false) = h.opcode (b true))
    (obs : ∀ q, NTable.OrderedReflection.prefixObserve (g.enter a) q =
      NTable.OrderedReflection.prefixObserve (h.enter b) q) :
    WithPhaseUniformity.Eqv false [Bit] (g.enter a) (h.enter b) (Bits m) := by
  have gReplay := cover_replay g a ag
  have hReplay := cover_replay h b bh
  have gp := NTable.OrderedReflection.prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false gReplay
    (cover g a).source_typed.hasType (g.enter_typed a).hasType)
  have hp := NTable.OrderedReflection.prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false hReplay
    (cover h b).source_typed.hasType (h.enter_typed b).hasType)
  exact gReplay.symm.trans ((RetainedBit.prefix_eq_iff_replay.1
    (fun q => (gp q).trans ((obs q).trans (hp q).symm))).trans hReplay)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.Nested
