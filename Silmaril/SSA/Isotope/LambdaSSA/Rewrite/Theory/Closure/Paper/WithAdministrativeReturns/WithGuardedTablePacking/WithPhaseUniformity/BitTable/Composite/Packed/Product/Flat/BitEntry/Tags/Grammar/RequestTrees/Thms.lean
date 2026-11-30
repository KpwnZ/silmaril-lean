module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.RequestTrees.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RequestTrees.Allocation
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RequestTrees.Outline

/-! # A literal one-request normal form for guarded latest-reply trees

Read back each guarded positional table as a capture-free loop on its
Bit tags. A child request can be moved to positional row zero by the
default-Paper outlining law on that loop. Its old arm jumps to the new
position with the current payload. Every later outline shifts the
existing positions together. The guarded packing seed connects both
loop representatives to their written CFGs.

Repeating the step once per nested request produces a literal one-request
table. The existing prefix reflection theorem for those tables then
applies at the shared ordered Unit exits.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees

open NTable.ClosedTail.Example (exitRoute exitRoute_typed UnitExits)
open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid CommonReachable)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K M L N : Nat} {t : Table K} {u : Table L} {d : NTable M} {e : NTable N}

theorem Table.outline_replay (t : Table K) (i : Fin (K+1)) (tag opcode : Bool) (a b : Tree K)
    (h : t.arm i tag = .ask opcode a b) :
    WithGuardedTablePacking.Eqv false [Bit] t.source (t.outline i tag opcode a b).source [Bit] :=
  outline_replay_proof t i tag opcode a b h

theorem Table.outline_requests (t : Table K) (i : Fin (K+1)) (tag opcode : Bool) (a b : Tree K)
    (h : t.arm i tag = .ask opcode a b) :
    (t.outline i tag opcode a b).nestedRequests + 1 = t.nestedRequests :=
  outline_requests_proof t i tag opcode a b h

/-- Compile a one-request table by outlining the first nested arm in
positional order, with the left tag preceding the right tag. The result
carries its checked literal allocation. -/
def Table.compile (t : Table K) : Σ M, {d : NTable M // Allocates t d} :=
  compileTable t

theorem Table.exists_allocation (t : Table K) : ∃ (M : Nat) (d : NTable M), Allocates t d :=
  ⟨t.compile.1, t.compile.2.1, t.compile.2.2⟩

theorem Allocates.size (a : Allocates t d) : M = K + t.nestedRequests :=
  allocation_size_proof a

theorem Allocates.start (a : Allocates t d) : d.start.val = t.start.val + t.nestedRequests :=
  allocation_start_proof a

theorem Allocates.replay (a : Allocates t d) :
    WithGuardedTablePacking.Eqv false [Bit] t.source d.source [Bit] :=
  allocation_replay_proof a

theorem Allocates.replay_withExit (a : Allocates t d) :
    WithPhaseUniformity.Eqv false [Bit] t.withExit (d.withExit exitRoute) UnitExits :=
  .lsubstPost (WithPhaseUniformity.ofTablePacking false a.replay) t.source_typed d.source_typed
    (fun _ _ hi => (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ exitRoute_typed.hasType)

theorem Allocates.prefix (a : Allocates t d) (q : Bool) :
    prefixObserve t.withExit q = prefixObserve (d.withExit exitRoute) q :=
  prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false a.replay_withExit
    t.withExit_typed.hasType (d.withExit_typed exitRoute_typed).hasType) q

/-- Any two allocations reduce prefix equality of the literal trees to a
common reachable table of their one-request normal forms. -/
theorem prefix_eq_iff_common (a : Allocates t d) (b : Allocates u e) :
    (∀ q, prefixObserve t.withExit q = prefixObserve u.withExit q) ↔
      Nonempty (CommonReachable d e) :=
  (show (∀ q, prefixObserve t.withExit q = prefixObserve u.withExit q) ↔
    ∀ q, prefixObserve (d.withExit exitRoute) q = prefixObserve (e.withExit exitRoute) q
      from ⟨fun h q => (a.prefix q).symm.trans ((h q).trans (b.prefix q)),
            fun h q => (a.prefix q).trans ((h q).trans (b.prefix q).symm)⟩).trans
    NTable.OrderedReflection.prefix_eq_iff_common

/-- Prefix and return equality characterizes replay at the written
endpoints in the opt-in theory. -/
theorem prefix_eq_iff_replay :
    (∀ q, prefixObserve t.withExit q = prefixObserve u.withExit q) ↔
      WithPhaseUniformity.Eqv false [Bit] t.withExit u.withExit UnitExits := by
  constructor
  · intro h
    obtain ⟨_, _, a⟩ := t.exists_allocation
    obtain ⟨_, _, b⟩ := u.exists_allocation
    obtain ⟨common⟩ := (prefix_eq_iff_common a b).1 h
    exact a.replay_withExit.trans (common.replay.trans b.replay_withExit.symm)
  · intro h
    exact prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false h t.withExit_typed.hasType u.withExit_typed.hasType)

/-- The validity criterion uses the same coherent shared-tensor,
central-unit strong Elgot Freyd model class as the one-request theorem. -/
theorem prefix_eq_iff_valid :
    (∀ q, prefixObserve t.withExit q = prefixObserve u.withExit q) ↔
      Valid t.withExit_typed.hasType u.withExit_typed.hasType :=
  ⟨fun h => WithPhaseUniformity.valid_of_eqv false (prefix_eq_iff_replay.1 h) _ _, prefix_eq_of_valid⟩

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees
