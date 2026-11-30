module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.RequestTrees.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedReflection.Prefix.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RequestTrees.Allocation
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RequestTrees.Outline
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RequestTrees.Packing

/-! # A literal one-request normal form for guarded latest-reply trees

Read back each guarded positional table as a capture-free loop on its
Bit tags. A child request can be moved to positional row zero by the
default-Paper outlining law on that loop. Its old arm jumps to the new
position with the current payload. Every later outline shifts the
existing positions together. The guarded packing seed connects both
loop representatives to their written CFGs.

Repeating the step once per nested request produces a literal one-request
table. With ordered Bit exits, packing gives every outward position
its own tag. The native decoder restores the written outward labels
before applying the one-request prefix reflection theorem.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees

open NTable.ClosedTail.Example (exitRoute exitRoute_typed UnitExits)
open NTable.OrderedReflection (prefixObserve prefix_eq_of_valid CommonReachable)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K M L N m : Nat} {E : Exits}

theorem Table.outline_replay (t : Table K) (i : Fin (K+1)) (tag opcode : Bool) (a b : Tree K)
    (h : t.arm i tag = .ask opcode a b) :
    WithGuardedTablePacking.Eqv false [Bit] t.source (t.outline i tag opcode a b).source [Bit] :=
  outline_replay_proof t i tag opcode a b h

theorem Table.outline_requests (t : Table K E) (i : Fin (K+1)) (tag opcode : Bool) (a b : Tree K E)
    (h : t.arm i tag = .ask opcode a b) :
    (t.outline i tag opcode a b).nestedRequests + 1 = t.nestedRequests :=
  outline_requests_proof t i tag opcode a b h

/-- Compile a one-request table by outlining the first nested arm in
positional order, with the left tag preceding the right tag. The result
carries its checked literal allocation. -/
def Table.compile (t : Table K E) : Σ M, {d : Flat M E // Allocates t d} :=
  compileTable t

theorem Table.exists_allocation (t : Table K E) : ∃ (M : Nat) (d : Flat M E), Allocates t d :=
  ⟨t.compile.1, t.compile.2.1, t.compile.2.2⟩

theorem Allocates.size {t : Table K E} {d : Flat M E} (a : Allocates t d) : M = K + t.nestedRequests :=
  allocation_size_proof a

theorem Allocates.start {t : Table K E} {d : Flat M E} (a : Allocates t d) : (Flat.start E d).val = t.start.val + t.nestedRequests :=
  allocation_start_proof a

/-- The written outward ordinal becomes its exact coproduct tag. -/
theorem Table.packExits_shape (t : Table K (.ordered m)) : t.source.packExits = t.packed :=
  pack_shape t

theorem Table.outline_ordered (t : Table K (.ordered m)) (i : Fin (K+1)) (tag opcode : Bool)
    (a b : Tree K (.ordered m)) (h : t.arm i tag = .ask opcode a b) :
    WithGuardedTablePacking.Eqv false [Bit] t.source (t.outline i tag opcode a b).source (OrderedExits.Bits m) :=
  decode_replay (outline_replay_proof t i tag opcode a b h)

namespace Ordered

variable {t : Table K (.ordered m)} {u : Table L (.ordered m)}
  {d : OrderedExits.Table M m} {e : OrderedExits.Table N m}

/-- Outlining gives native replay from the original tree CFG to the
literal compiled one-request table, at the original outward labels. -/
theorem allocation_replay (a : Allocates t d) :
    WithGuardedTablePacking.Eqv false [Bit] t.source d.source (OrderedExits.Bits m) :=
  decode_replay (u := ofOrdered d) (allocation_replay_proof a)

/-- The executable compiler's scoped graph erases to the literal replay endpoint. -/
theorem compile_replay (t : Table K (.ordered m)) :
    WithGuardedTablePacking.Eqv false [Bit] t.source t.compile.2.1.flat.erase (OrderedExits.Bits m) :=
  allocation_replay t.compile.2.2

theorem allocation_prefix (a : Allocates t d) (q : Bool) :
    prefixObserve t.source q = prefixObserve d.source q :=
  prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false
    (WithPhaseUniformity.ofTablePacking false (allocation_replay a)) t.source_typed.hasType d.source_typed.hasType) q

/-- Prefixes and ordered successful returns recover a row bisimulation
of the compiled tables, including at rows with no path to an exit. -/
theorem prefix_eq_iff_bisimulation (a : Allocates t d) (b : Allocates u e) :
    (∀ q, prefixObserve t.source q = prefixObserve u.source q) ↔ ∃ R, OrderedExits.Bisimulation d e R :=
  Iff.trans ⟨fun h q => (allocation_prefix a q).symm.trans ((h q).trans (allocation_prefix b q)),
    fun h q => (allocation_prefix a q).trans ((h q).trans (allocation_prefix b q).symm)⟩
    OrderedExits.prefix_eq_iff_bisimulation

/-- Equality of visible prefixes and ordered returns characterizes
native replay between the written request-tree CFGs. -/
theorem prefix_eq_iff_replay :
    (∀ q, prefixObserve t.source q = prefixObserve u.source q) ↔
      WithPhaseUniformity.Eqv false [Bit] t.source u.source (OrderedExits.Bits m) :=
  ⟨fun h => by
    let a := t.compile.2.2
    let b := u.compile.2.2
    obtain ⟨_, sim⟩ := (prefix_eq_iff_bisimulation a b).1 h
    exact (WithPhaseUniformity.ofTablePacking false (allocation_replay a)).trans
      (sim.replay.trans (WithPhaseUniformity.ofTablePacking false (allocation_replay b)).symm),
    fun h => prefix_eq_of_valid (WithPhaseUniformity.valid_of_eqv false h t.source_typed.hasType u.source_typed.hasType)⟩

/-- The supported coherent shared-tensor, central-unit strong Elgot
Freyd models give the same validity criterion at these literal endpoints. -/
theorem prefix_eq_iff_valid :
    (∀ q, prefixObserve t.source q = prefixObserve u.source q) ↔
      Valid t.source_typed.hasType u.source_typed.hasType :=
  ⟨fun h => WithPhaseUniformity.valid_of_eqv false (prefix_eq_iff_replay.1 h) _ _, prefix_eq_of_valid⟩

end Ordered

variable {t : Table K} {u : Table L} {d : NTable M} {e : NTable N}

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
