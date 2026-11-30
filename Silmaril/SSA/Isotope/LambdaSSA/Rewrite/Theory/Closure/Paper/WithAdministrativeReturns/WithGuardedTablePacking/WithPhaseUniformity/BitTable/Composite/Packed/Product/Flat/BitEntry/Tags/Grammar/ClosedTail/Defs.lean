module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Bisimulation.Defs

/-! # A closed suffix of literal positional tables -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable

open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K N P : Nat}

/-- Relabel the local destinations and preserve the outward reply. -/
def NLeaf.rename (ρ : Fin (K + 1) → Fin (N + 1)) : NLeaf K → NLeaf N
  | .exit => .exit
  | .goto j => .goto (ρ j)

namespace NTable

/-- The literal entry lies in the suffix. Every retained row keeps its
request and both replies. A retained jump is restricted to the suffix
by the type of the small destination. The prefix rows are unrestricted. -/
structure ClosedTail (small : NTable K) (large : NTable (K + (P + 1))) : Prop where
  start : large.start = tailIdx P small.start
  label : ∀ i, large.label (tailIdx P i) = small.label i
  branch : ∀ i tag, large.branch (tailIdx P i) tag = (small.branch i tag).rename (tailIdx P)

/-- Graph reachability from the literal entry over either reply arm. -/
inductive Reachable (table : NTable K) : Fin (K + 1) → Prop
  | entry : Reachable table table.start
  | jump {i j : Fin (K + 1)} {tag : Bool} :
      Reachable table i → table.branch i tag = .goto j → Reachable table j

/-- Route the outward Bit through the same guarded continuation on both
tables. Its destination list is the original ordered outward interface
of the resulting CFG. The continuation may also use the entry capture. -/
def withExit (table : NTable K) (k : Region signature.Instr) : Region signature.Instr :=
  table.source.lsubst (fun _ => k)

theorem withExit_typed (table : NTable K) {L : LCtx (Ty Empty)} {k : Region signature.Instr}
    (hk : ValueBranches [Bit, Bit] k L) : ValueBranches [Bit] (table.withExit k) L :=
  table.source_typed.lsubst (fun _ _ hi =>
    (List.mem_singleton.mp (List.mem_of_getElem? hi)).symm ▸ hk)

end NTable
end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable
