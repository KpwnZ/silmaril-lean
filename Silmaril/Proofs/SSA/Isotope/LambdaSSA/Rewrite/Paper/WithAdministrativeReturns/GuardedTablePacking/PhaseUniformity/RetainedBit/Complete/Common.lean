module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.Complete.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit

open TwoExitPoll (encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)

variable {K L N m : Nat} {t : Table K m} {u : Table L m}
local notation "Pair" => State K × State L

private inductive Reached (t : Table K m) (u : Table L m) : Pair → Prop
  | start (q : Bool) : Reached t u ((t.start,q),(u.start,q))
  | jump {p : Pair} (h : Reached t u p) (tag pl : Bool) (s : State K) (v : State L)
      (hl : t.action p.1.1 p.1.2 tag pl = (.jump s.1,s.2))
      (hr : u.action p.2.1 p.2.2 tag pl = (.jump v.1,v.2)) : Reached t u (s,v)

private theorem reached_rel {R : State K → State L → Prop}
    (bis : Bisimulation t u R) (start : ∀ q, R (t.start,q) (u.start,q))
    {p : Pair} (h : Reached t u p) : R p.1 p.2 := by
  induction h with
  | start q => exact start q
  | jump _ tag pl s v hl hr ih =>
    have hs := bis.reply _ _ ih tag pl
    rw [hl, hr] at hs
    cases hs with
    | inr h => exact h

private abbrev Live (t : Table K m) (u : Table L m) := {p : Pair // Reached t u p}

private theorem bit_inj {b c : Bool} (h : encodeBit (bit b) = encodeBit (bit c)) : b = c := by
  cases b <;> cases c <;> first | rfl | cases h

private def joint {R : State K → State L → Prop} (bis : Bisimulation t u R)
    (start : ∀ q, R (t.start,q) (u.start,q)) (p : Live t u) (tag pl : Bool) :
    (Fin m × Bool) ⊕ Live t u :=
  match hl : t.action p.val.1.1 p.val.1.2 tag pl, hr : u.action p.val.2.1 p.val.2.2 tag pl with
  | (.jump i,b), (.jump j,c) => .inr ⟨((i,b),(j,c)), p.property.jump tag pl (i,b) (j,c) hl hr⟩
  | (.exit e,b), (.exit _,_) => .inl (e,b)
  | (.jump _,_), (.exit _,_) => by
    have h := bis.reply _ _ (reached_rel bis start p.property) tag pl
    rw [hl, hr] at h
    exact False.elim (by cases h)
  | (.exit _,_), (.jump _,_) => by
    have h := bis.reply _ _ (reached_rel bis start p.property) tag pl
    rw [hl, hr] at h
    exact False.elim (by cases h)

private def routePair {S : Type} (idx : S → Fin (N+1)) :
    (Fin m × Bool) ⊕ S → ResidualAction N m
  | .inl (e,b) => .exit e b
  | .inr p => .jump (idx p)

private theorem route_map {S : Type} {M : Nat} (idx : S → Fin (N+1)) (f : Fin (N+1) → Fin (M+1))
    (a : (Fin m × Bool) ⊕ S) :
    (routePair idx a).map f = routePair (f ∘ idx) a := by
  cases a with
  | inl out => cases out; rfl
  | inr p => rfl

private theorem return_eq {R : State K → State L → Prop} {i j : Fin m} {b c : Bool}
    (h : Sum.LiftRel Eq R (follow ((.exit i,b) : OrderedExits.Leaf K m × Bool))
      (follow ((.exit j,c) : OrderedExits.Leaf L m × Bool))) :
    (i,b) = (j,c) := by
  cases h with
  | inl h => exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (bit_inj (congrArg Prod.snd h))

private theorem routed_left {R : State K → State L → Prop} (bis : Bisimulation t u R)
    (start : ∀ q, R (t.start,q) (u.start,q)) (p : Live t u) (tag pl : Bool) :
    routePair (N := K+1+K) (fun j : Live t u => residualIndex j.val.1) (joint bis start p tag pl) =
      residualAction (t.action p.val.1.1 p.val.1.2 tag pl) := by
  unfold joint
  split <;> rename_i hl hr
  · exact congrArg residualAction hl.symm
  · exact congrArg residualAction hl.symm
  · exfalso
    have h := bis.reply _ _ (reached_rel bis start p.property) tag pl
    rw [hl, hr] at h
    cases h
  · exfalso
    have h := bis.reply _ _ (reached_rel bis start p.property) tag pl
    rw [hl, hr] at h
    cases h

private theorem routed_right {R : State K → State L → Prop} (bis : Bisimulation t u R)
    (start : ∀ q, R (t.start,q) (u.start,q)) (p : Live t u) (tag pl : Bool) :
    routePair (N := L+1+L) (fun j : Live t u => residualIndex j.val.2) (joint bis start p tag pl) =
      residualAction (u.action p.val.2.1 p.val.2.2 tag pl) := by
  unfold joint
  split <;> rename_i hl hr
  · exact congrArg residualAction hr.symm
  · have hh := bis.reply _ _ (reached_rel bis start p.property) tag pl
    rw [hl, hr] at hh
    exact (congrArg (fun (a : Fin m × Bool) => ResidualAction.exit a.1 a.2) (return_eq hh)).trans
      (congrArg residualAction hr.symm)
  · exfalso
    have h := bis.reply _ _ (reached_rel bis start p.property) tag pl
    rw [hl, hr] at h
    cases h
  · exfalso
    have h := bis.reply _ _ (reached_rel bis start p.property) tag pl
    rw [hl, hr] at h
    cases h

private theorem joint_jump {R : State K → State L → Prop} (bis : Bisimulation t u R)
    (start : ∀ q, R (t.start,q) (u.start,q)) (p : Live t u) (tag pl : Bool)
    (s : State K) (v : State L)
    (hl : t.action p.val.1.1 p.val.1.2 tag pl = (.jump s.1,s.2))
    (hr : u.action p.val.2.1 p.val.2.2 tag pl = (.jump v.1,v.2)) :
    joint bis start p tag pl = .inr ⟨(s,v), p.property.jump tag pl s v hl hr⟩ := by
  unfold joint
  split <;> rename_i h₁ h₂
  · rcases s with ⟨i,b⟩
    rcases v with ⟨j,c⟩
    have h := Prod.mk.inj (h₁.symm.trans hl)
    have h' := Prod.mk.inj (h₂.symm.trans hr)
    cases h.1
    cases h.2
    cases h'.1
    cases h'.2
    rfl
  · cases congrArg Prod.fst (h₁.symm.trans hl)
  · cases congrArg Prod.fst (h₂.symm.trans hr)
  · cases congrArg Prod.fst (h₁.symm.trans hl)

theorem common_of_bisimulation_proof {R : State K → State L → Prop}
    (bis : Bisimulation t u R) (start : ∀ q, R (t.start,q) (u.start,q)) : Nonempty (CommonResidual t u) := by
  classical
  let first (q : Bool) : Live t u := ⟨_, Reached.start q⟩
  let : Nonempty (Live t u) := ⟨first false⟩
  let : Finite (Live t u) := Finite.of_injective Subtype.val Subtype.val_injective
  let := Fintype.ofFinite (Live t u)
  let n := Fintype.card (Live t u) - 1
  have count : Fintype.card (Live t u) = n+1 := by
    dsimp [n]
    have := Fintype.card_pos (α := Live t u)
    omega
  let idx : Live t u ≃ Fin (n+1) := Fintype.equivFinOfCardEq count
  let entry (q : Bool) := idx (first q)
  let g : ResidualGraph n m :=
    ⟨fun i => t.label (idx.symm i).val.1.1, fun i => t.query (idx.symm i).val.1.1 (idx.symm i).val.1.2,
      fun i tag pl => routePair idx (joint bis start (idx.symm i) tag pl)⟩
  let f (i : Fin (n+1)) := residualIndex (idx.symm i).val.1
  let h (i : Fin (n+1)) := residualIndex (idx.symm i).val.2
  have left : ResidualMap g t.residualGraph f := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; simp only [g, Table.residualGraph, f, residualState_index]
    · intro i; simp only [g, Table.residualGraph, f, residualState_index]
    · intro i tag pl
      rw [show g.action i tag pl = _ from rfl, route_map]
      have comp : f ∘ idx = (fun j : Live t u => residualIndex j.val.1) := by
        funext j
        change residualIndex (idx.symm (idx j)).val.1 = _
        rw [Equiv.symm_apply_apply]
      rw [comp]
      simpa only [f, Table.residualGraph, residualState_index]
        using routed_left bis start (idx.symm i) tag pl
  have right : ResidualMap g u.residualGraph h := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simpa only [g, Table.residualGraph, h, residualState_index] using
        bis.opcode _ _ (reached_rel bis start (idx.symm i).property)
    · intro i
      simpa only [g, Table.residualGraph, h, residualState_index] using
        bis.query _ _ (reached_rel bis start (idx.symm i).property)
    · intro i tag pl
      rw [show g.action i tag pl = _ from rfl, route_map]
      have comp : h ∘ idx = (fun j : Live t u => residualIndex j.val.2) := by
        funext j
        change residualIndex (idx.symm (idx j)).val.2 = _
        rw [Equiv.symm_apply_apply]
      rw [comp]
      simpa only [h, Table.residualGraph, residualState_index]
        using routed_right bis start (idx.symm i) tag pl
  have reached {p : Pair} (hp : Reached t u p) : g.Reachable entry (idx ⟨p,hp⟩) := by
    induction hp with
    | start q => exact .start q
    | @jump p hp tag pl s v hl hr ih =>
      apply ResidualGraph.Reachable.next ih tag pl
      simp only [g, Equiv.symm_apply_apply, joint_jump bis start ⟨p,hp⟩ tag pl s v hl hr, routePair]
  refine ⟨⟨n, g, entry, f, h, left, right, ?_, ?_, ?_⟩⟩
  · intro q; simp [entry, f, first]
  · intro q; simp [entry, h, first]
  · intro i
    have hi : g.Reachable entry (idx (idx.symm i)) := reached (idx.symm i).property
    simpa only [Equiv.apply_symm_apply] using hi

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit
