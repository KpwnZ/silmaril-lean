module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.ClosedTail.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.Thms

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.ClosedTail

open Silmaril.DeBruijn (lift)
open Paper.WithCaseBind.BitQuery (signature)
open Paper.TypeCategory (ofRegion ofRegion_eq_iff)
open Paper.WithAdministrativeReturns.WithGuardedTablePacking.BitLoop (State)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)

variable {K N P : Nat}

private theorem rename_action (ρ : Fin (K + 1) → Fin (N + 1)) (b : NLeaf K) (x : Bool) :
    (b.rename ρ).toAct x = (b.toAct x).map ρ := by
  cases b <;> rfl

theorem reachable_proof {small : NTable K} {large : NTable (K + (P + 1))}
    (cert : small.ClosedTail large) {i : Fin (K + (P + 1) + 1)} :
    large.Reachable i ↔ ∃ j, small.Reachable j ∧ tailIdx P j = i := by
  constructor
  · intro reachable
    induction reachable with
    | entry => exact ⟨small.start, .entry, cert.start.symm⟩
    | @jump i target tag _ edge ih =>
      obtain ⟨j, reachable, rfl⟩ := ih
      rw [cert.branch] at edge
      cases next : small.branch j tag with
      | exit => rw [next] at edge; cases edge
      | goto k =>
        rw [next] at edge
        exact ⟨k, .jump reachable next, NLeaf.goto.inj edge⟩
  · rintro ⟨j, reachable, rfl⟩
    induction reachable with
    | entry => exact cert.start ▸ .entry
    | @jump i target tag _ edge ih =>
      exact .jump ih (by rw [cert.branch, edge]; rfl)

theorem replay_proof {small : NTable K} {large : NTable (K + (P + 1))}
    (cert : small.ClosedTail large) :
    WithGuardedTablePacking.Eqv false [Bit] large.source small.source [Bit] := by
  have prog (i : Fin (K + 1)) : small.router.prog i = large.router.prog (tailIdx P i) := by
    simp only [NTable.router, Router.ofLabels, ← cert.label i]
  have actions (i : Fin (K + 1)) (tag x : Bool) :
      large.router.act (tailIdx P i) tag x = (small.router.act i tag x).map (tailIdx P) := by
    cases tag <;> simp only [NTable.router, Router.ofLabels, NTable.act, cert.branch, rename_action]
  have entered := Router.tail_arrow large.router small.router prog actions small.start
  rw [← cert.start] at entered
  have ordinary : Paper.Eqv [State] (small.router.entered small.start) (large.router.entered large.start) [Bit] :=
    (ofRegion_eq_iff _ _).1 entered
  have underEntry : Paper.Eqv [Bit] (seqRegion (.br 0 (.inl (.var 0))) (small.router.entered small.start))
      (seqRegion (.br 0 (.inl (.var 0))) (large.router.entered large.start)) [Bit] :=
    Paper.lsubst_singleton_congr bitState_typed (ordinary.renameVars ((Ren.wk [] Bit).lift State))
  exact large.source_eqv_entered.trans ((Paper.Extension.Eqv.paper underEntry.symm).trans small.source_eqv_entered.symm)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.NTable.ClosedTail
