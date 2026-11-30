module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.RequestTrees.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RequestTrees.Outline

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees

open Paper.WithCaseBind.BitQuery (signature)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit)
open scoped BigOperators

variable {K M : Nat} {E : Exits}

private theorem rename_requests {f : Fin (K+1) → Fin (M+1)} (t : Tree K E) :
    (t.rename f).requests = t.requests := by
  induction t with
  | leaf b => rfl
  | ask l a b ia ib => simp [Tree.rename, Tree.requests, ia, ib]

theorem outline_requests_proof (t : Table K E) (i : Fin (K+1)) (tag opcode : Bool) (l r : Tree K E)
    (h : t.arm i tag = .ask opcode l r) :
    (t.outline i tag opcode l r).nestedRequests + 1 = t.nestedRequests := by
  let u := t.outline i tag opcode l r
  let count := fun j => (t.arm j false).requests + (t.arm j true).requests
  let after := fun j : Fin (K+1) => (u.arm j.succ false).requests + (u.arm j.succ true).requests
  have front : (u.arm 0 false).requests + (u.arm 0 true).requests = l.requests + r.requests := by
    exact congrArg₂ (· + ·) (rename_requests l) (rename_requests r)
  have elsewhere (j : Fin (K+1)) (hj : j ≠ i) : after j = count j := by
    simp [after, count, u, Table.outline, hj, rename_requests]
  have here : after i + (1 + l.requests + r.requests) = count i := by
    cases tag
    · simp [after, count, u, Table.outline, rename_requests, h, Tree.requests]
      omega
    · simp [after, count, u, Table.outline, rename_requests, h, Tree.requests]
  have erased : ∑ j ∈ Finset.univ.erase i, after j = ∑ j ∈ Finset.univ.erase i, count j :=
    Finset.sum_congr rfl (fun j hj => elsewhere j (Finset.mem_erase.1 hj).1)
  have splitAfter := Finset.sum_erase_add Finset.univ after (Finset.mem_univ i)
  have splitBefore := Finset.sum_erase_add Finset.univ count (Finset.mem_univ i)
  change (∑ j : Fin (K+2), ((u.arm j false).requests + (u.arm j true).requests)) + 1 =
    ∑ j : Fin (K+1), count j
  rw [Fin.sum_univ_succ, front]
  change l.requests + r.requests + (∑ j, after j) + 1 = ∑ j, count j
  omega

private def terminal : Tree K E → Leaf K E
  | .leaf target => target
  | .ask _ _ _ => Leaf.localTarget 0 E

private def terminalTable (t : Table K E) : Flat K E :=
  Flat.ofLeaves t.label t.start E (fun i tag => terminal (t.arm i tag))

private theorem closed (t : Table K E)
    (h : ¬ ∃ i tag l a b, t.arm i tag = .ask l a b) :
    t = Flat.trees E (terminalTable t) := by
  have arms : t.arm = fun i tag => .leaf (terminal (t.arm i tag)) := by
    funext i tag
    cases edge : t.arm i tag with
    | leaf b => rfl
    | ask l a b => exact (h ⟨i, tag, l, a, b, edge⟩).elim
  have eq : t = ⟨t.label, _, t.start⟩ := congrArg (fun a => Table.mk _ a _) arms
  exact eq.trans (by cases E <;> rfl)

private def sites (K : Nat) : List (Fin (K + 1) × Bool) :=
  (List.finRange (K + 1)).flatMap (fun i => [(i, false), (i, true)])

private def isRequest : Tree K E → Bool
  | .leaf _ => false
  | .ask _ _ _ => true

private def next (t : Table K E) : Option (Fin (K + 1) × Bool) :=
  (sites K).find? (fun p => isRequest (t.arm p.1 p.2))

private theorem no_request (t : Table K E) (h : next t = none) :
    ¬ ∃ i tag l a b, t.arm i tag = .ask l a b := by
  rintro ⟨i, tag, l, a, b, edge⟩
  have mem : (i, tag) ∈ sites K := by
    apply List.mem_flatMap.2
    exact ⟨i, List.mem_finRange i, by cases tag <;> simp⟩
  have stop := List.find?_eq_none.1 h (i, tag) mem
  exact stop (by simp [edge, isRequest])

private theorem not_leaf (t : Table K E) (i : Fin (K+1)) (tag : Bool)
    (h : next t = some (i, tag)) (b : Leaf K E) (edge : t.arm i tag = .leaf b) : False := by
  have seen := List.find?_some h
  change isRequest (t.arm i tag) = true at seen
  rw [edge] at seen
  cases seen

/-- Start with the first nested arm in positional and tag order. -/
def compileTable {K : Nat} (t : Table K E) : Σ M, {d : Flat M E // Allocates t d} :=
  match h : next t with
  | none =>
    ⟨K, terminalTable t, Eq.rec (motive := fun u _ => Allocates u (terminalTable t))
      (.done (terminalTable t)) (closed t (no_request t h)).symm⟩
  | some (i, tag) =>
    match edge : t.arm i tag with
    | .leaf b => (not_leaf t i tag h b edge).elim
    | .ask l a b =>
      let out := compileTable (K := K+1) (t.outline i tag l a b)
      ⟨out.1, out.2.1, .outline edge out.2.2⟩
termination_by t.nestedRequests
decreasing_by
  have count := outline_requests_proof t i tag l a b edge
  omega

theorem allocation_size_proof {t : Table K E} {d : Flat M E} (a : Allocates t d) :
    M = K + t.nestedRequests := by
  induction a with
  | done d =>
    have zero : (Flat.trees E d).nestedRequests = 0 := by
      cases E <;> simp [Table.nestedRequests, Flat.trees, NTable.trees, ofOrdered, Tree.requests]
    rw [zero, Nat.add_zero]
  | outline edge _ ih =>
    rw [ih]
    have count := outline_requests_proof _ _ _ _ _ _ edge
    omega

theorem allocation_start_proof {t : Table K E} {d : Flat M E} (a : Allocates t d) :
    (Flat.start E d).val = t.start.val + t.nestedRequests := by
  induction a with
  | done d =>
    cases E <;> simp [Table.nestedRequests, Flat.trees, Flat.start, NTable.trees, ofOrdered, Tree.requests]
  | @outline K M t d i tag opcode l r edge _ ih =>
    have count := outline_requests_proof _ _ _ _ _ _ edge
    change (Flat.start E d).val = t.start.val + 1 + (t.outline i tag opcode l r).nestedRequests at ih
    omega

theorem allocation_replay_proof {t : Table K E} {d : Flat M E} (a : Allocates t d) :
    WithGuardedTablePacking.Eqv false [Bit] t.packed (Flat.trees E d).packed [E.result] := by
  induction a with
  | done d => exact .refl (Flat.trees E d).packed_typed.hasType
  | outline edge _ ih => exact (outline_replay_proof _ _ _ _ _ _ edge).trans ih

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RequestTrees
