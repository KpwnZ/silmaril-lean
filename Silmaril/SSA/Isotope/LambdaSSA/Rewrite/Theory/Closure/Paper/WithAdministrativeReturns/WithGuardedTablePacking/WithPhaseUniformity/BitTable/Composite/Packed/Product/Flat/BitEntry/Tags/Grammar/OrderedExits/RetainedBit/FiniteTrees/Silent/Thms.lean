module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Thms

import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Replay

import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.SelectedReflection
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.SelectedExecution

/-! # Native elimination of ranked silent paths

The written headers have arbitrary positions in two nonempty blocks.
A block of silent headers is solved by its rank on header and payload
pairs, with observable requests and ordered returns as its exits.
The request block then uses the finite-tree outlining theorem. The
literal normalized entry selects its own request or return on each
public input Bit.

Reflection compares the two selected inputs separately. An immediate
return offers an empty successful word, and a request offers an empty
pending prefix. Duplicating an individual request seed meets the
existing residual cover's entry hypothesis for that comparison.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent

open OrderedExits (Bits)
open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid)
open Paper.WithCaseBind.BitQuery.RequestTree (Word)
open TwoExitPoll (Result encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit bit)

variable {V S m : Nat}

theorem Table.enter_typed (t : Table V S m) (i : Fin (lastHeader V S+1)) :
    ValueBranches [Bit] (t.enter i) (Bits m) :=
  .cfg (fun _ => Bit) (.br (at_header i) (.var (i := 0) rfl))
    (fun j => (t.program j).written_typed emptyHistory)

theorem Table.source_typed (t : Table V S m) : ValueBranches [Bit] t.source (Bits m) :=
  t.enter_typed t.start

/-- Native replay at the original and normalized literal CFGs, with
the original ordered exits and both public Bit inputs. -/
theorem Table.normalize_replay (t : Table V S m) (i : Fin (lastHeader V S+1)) :
    WithGuardedTablePacking.Eqv false [Bit] (t.enter i) (t.normalized i) (Bits m) :=
  normalize_replay_proof t i

theorem Table.normalize_valid (t : Table V S m) (i : Fin (lastHeader V S+1)) :
    Valid (t.enter_typed i).hasType (t.normalized_typed i).hasType :=
  WithPhaseUniformity.valid_of_eqv false (WithPhaseUniformity.ofTablePacking false (t.normalize_replay i))
    (t.enter_typed i).hasType (t.normalized_typed i).hasType

theorem Table.prefix_normalized (t : Table V S m) (i : Fin (lastHeader V S+1)) (b : Bool) :
    prefixObserve (t.enter i) b = prefixObserve (t.normalized i) b :=
  prefix_eq_of_valid (t.normalize_valid i) b

/-- Reflection reduces to replay at normalized CFGs with their
literal selected entries. -/
theorem replay_iff_normalized {V' S' : Nat} (t : Table V S m) (u : Table V' S' m) :
    WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) ↔
      WithPhaseUniformity.Eqv false [Bit] (t.normalized t.start) (u.normalized u.start) (Bits m) :=
  let l := WithPhaseUniformity.ofTablePacking false (t.normalize_replay t.start)
  let r := WithPhaseUniformity.ofTablePacking false (u.normalize_replay u.start)
  ⟨fun e => l.symm.trans (e.trans r), fun e => l.trans (e.trans r.symm)⟩

section SelectedEntries

variable {N M : Nat} {g : ResidualGraph N m} {h : ResidualGraph M m}
  {a : Bool → ResidualAction N m} {c : Bool → ResidualAction M m}

/-- Duplicating the selected seed gives its original observation at
either public input. -/
theorem selected_prefix_at_seed (g : ResidualGraph N m) (a : Bool → ResidualAction N m) (b q : Bool) :
    prefixObserve (selectedCFG g a) b = prefixObserve (selectedCFG g (fun _ => a b)) q :=
  selected_prefix_constant_proof g a b q

/-- The empty successful word identifies a direct ordinal and payload. -/
theorem selected_empty_success (g : ResidualGraph N m) (a : Bool → ResidualAction N m)
    (b : Bool) (r : Result) :
    (.ok r, (1 : Word)) ∈ (prefixObserve (selectedCFG g a) b).outcomes ↔
      ∃ e p, a b = .exit e p ∧ r = (e.val, encodeBit (bit p)) :=
  selected_empty_success_proof g a b r

/-- An empty pending prefix identifies a request seed and its opcode. -/
theorem selected_pending (g : ResidualGraph N m) (a : Bool → ResidualAction N m)
    (b l : Bool) :
    (.error l, (1 : Word)) ∈ (prefixObserve (selectedCFG g a) b).outcomes ↔
      ∃ j, a b = .jump j ∧ g.opcode j = l :=
  selected_pending_proof g a b l

/-- At one input, observational equality characterizes replay of the
two literal CFGs with that input's seed copied onto both constructors. -/
theorem selected_seed_prefix_eq_iff_replay (b : Bool) :
    prefixObserve (selectedCFG g a) b = prefixObserve (selectedCFG h c) b ↔
      WithPhaseUniformity.Eqv false [Bit]
        (selectedCFG g (fun _ => a b)) (selectedCFG h (fun _ => c b)) (Bits m) :=
  ⟨selected_seed_replay_proof b, fun e => (selected_prefix_at_seed g a b b).trans
    ((prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false e
      (selectedCFG_typed g _).hasType (selectedCFG_typed h _).hasType) b).trans (selected_prefix_at_seed h c b b).symm)⟩

/-- The two actual public constructors combine the individual seed
comparisons into native replay at the written selected entries. -/
theorem selected_prefix_eq_iff_replay :
    (∀ b, prefixObserve (selectedCFG g a) b = prefixObserve (selectedCFG h c) b) ↔
      WithPhaseUniformity.Eqv false [Bit] (selectedCFG g a) (selectedCFG h c) (Bits m) :=
  ⟨selected_replay_proof, fun e => prefix_eq_of_valid
    (WithPhaseUniformity.valid_of_eqv false e (selectedCFG_typed g a).hasType (selectedCFG_typed h c).hasType)⟩

end SelectedEntries

variable {V' S' : Nat} {t : Table V S m} {u : Table V' S' m}

/-- In the ranked silent fragment, the original prefix and ordered
returns at both public Bits characterize native replay. -/
theorem prefix_eq_iff_replay :
    (∀ b, prefixObserve t.source b = prefixObserve u.source b) ↔
      WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) :=
  ⟨fun h => (replay_iff_normalized t u).2 (selected_prefix_eq_iff_replay.1
      (fun b => (t.prefix_normalized t.start b).symm.trans ((h b).trans (u.prefix_normalized u.start b)))),
    fun e => prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false e t.source_typed.hasType u.source_typed.hasType)⟩

/-- The validity criterion has the existing coherent shared-tensor,
central-unit strong Elgot Freyd model hypotheses. -/
theorem prefix_eq_iff_valid :
    (∀ b, prefixObserve t.source b = prefixObserve u.source b) ↔
      Valid t.source_typed.hasType u.source_typed.hasType :=
  ⟨fun h => WithPhaseUniformity.valid_of_eqv false (prefix_eq_iff_replay.1 h) _ _, prefix_eq_of_valid⟩

theorem replay_iff_valid :
    WithPhaseUniformity.Eqv false [Bit] t.source u.source (Bits m) ↔
      Valid t.source_typed.hasType u.source_typed.hasType :=
  prefix_eq_iff_replay.symm.trans prefix_eq_iff_valid

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent
