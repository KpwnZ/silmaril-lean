module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Defs

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees

open OrderedExits (Bits)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K m n : Nat}

theorem Program.written_typed_proof : {n : Nat} → (p : Program K m n) → (h : History n) →
    {Γ : VCtx (Ty Empty)} → ValueBranches (Bit :: Γ) (p.written h) (Bits (K+1) ++ Bits m)
  | _, .stop a, h, Γ => by
    rw [written]
    exact payloadCase_typed (Γ := Bit :: Γ) (index := 0) rfl _
  | _, .ask op query l r, h, Γ => by
    rw [written]
    exact .case (.op (.case (.var (i := 0) rfl) (literal_value _).hasType (literal_value _).hasType))
      (.case (.var (i := 1) rfl)
        ((l.written_typed_proof (push h false)).renameVars (SSA.Ren.wk (Bit :: Bit :: Γ) Ty.unit))
        ((l.written_typed_proof (push h true)).renameVars (SSA.Ren.wk (Bit :: Bit :: Γ) Ty.unit)))
      (.case (.var (i := 1) rfl)
        ((r.written_typed_proof (push h false)).renameVars (SSA.Ren.wk (Bit :: Bit :: Γ) Ty.unit))
        ((r.written_typed_proof (push h true)).renameVars (SSA.Ren.wk (Bit :: Bit :: Γ) Ty.unit)))

theorem Table.enter_typed_proof (t : Table K m) (i : Fin (K+1)) :
    ValueBranches [Bit] (t.enter i) (Bits m) :=
  .cfg (fun _ => Bit) (.br (at_header i) (.var (i := 0) rfl))
    (fun j => (t.program j).written_typed_proof emptyHistory)

theorem Table.source_typed_proof (t : Table K m) : ValueBranches [Bit] t.source (Bits m) :=
  t.enter_typed_proof t.start

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees
