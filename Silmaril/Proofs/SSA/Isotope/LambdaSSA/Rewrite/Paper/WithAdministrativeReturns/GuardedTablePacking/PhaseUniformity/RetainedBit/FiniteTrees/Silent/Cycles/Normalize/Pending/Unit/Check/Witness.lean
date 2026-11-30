module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.GuardedTablePacking.PhaseUniformity.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Worklist

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check

open Paper.WithCaseBind.BitQuery.RequestTree (Word event)
open TwoExitPoll (encodeBit)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)

variable {N M m : Nat} (g : UnitTable N m) (h : UnitTable M m)
  (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m)

private theorem outcome_inj : Function.Injective (Observed.outcome (m := m)) := by
  intro x y eq
  cases x with
  | pending op q =>
    cases y with
    | pending op' q' =>
      have same := Prod.mk.inj (Except.error.inj eq)
      rw [same.1,same.2]
    | returned => cases eq
  | returned e v =>
    cases y with
    | pending => cases eq
    | returned e' v' =>
      have same := Prod.mk.inj (Except.ok.inj eq)
      have bits : v = v' := by
        have equal := same.2
        cases v <;> cases v' <;> first | rfl | cases equal
      rw [Fin.ext same.1,bits]

private theorem peek_spec (g : UnitTable N m) (x : ResidualAction N m) (o : Observed m) :
    (o.outcome,(1 : Word)) ∈ (action g.row x).outcomes ↔ peek g x = some o := by
  cases x with
  | exit e v =>
    rw [action_exit]
    simp only [Set.mem_singleton_iff, Prod.mk.injEq, and_true]
    change o.outcome = (Observed.returned e v).outcome ↔ some (.returned e v) = some o
    simp only [outcome_inj.eq_iff, Option.some.injEq, eq_comm]
  | jump j =>
    induction j using Fin.cases with
    | zero => simp [peek, spin_empty g.row rfl]
    | succ i =>
      rw [action_jump, UnitTable.row, Fin.cases_succ, UnitTable.requestRow, pending_at_empty]
      change o.outcome = (Observed.pending (m := m) (g.opcode i) (g.query i)).outcome ↔
        some (.pending (g.opcode i) (g.query i)) = some o
      simp only [outcome_inj.eq_iff, Option.some.injEq, eq_comm]

private theorem classified {t : Task N M m} {p : Pair N M} (he : classify t = .requests p) :
    t.1 = .jump p.1.succ ∧ t.2 = .jump p.2.succ := by
  obtain ⟨x,y⟩ := t
  cases x with
  | exit e v =>
    cases y <;> simp [classify] at he
    split at he <;> cases he
  | jump i =>
    cases y with
    | exit => cases he
    | jump j =>
      induction i using Fin.cases <;> induction j using Fin.cases <;> simp [classify] at he
      subst p
      exact ⟨rfl,rfl⟩

private theorem clash_peek (t : Task N M m) (he : classify t = .clash) :
    peek g t.1 ≠ peek h t.2 := by
  obtain ⟨x,y⟩ := t
  cases x with
  | exit e v =>
    cases y with
    | exit e' v' =>
      intro equal
      obtain ⟨rfl,rfl⟩ := Observed.returned.inj (Option.some.inj equal)
      simp [classify] at he
    | jump j => induction j using Fin.cases <;> simp [peek]
  | jump i =>
    cases y with
    | exit => induction i using Fin.cases <;> simp [peek]
    | jump j =>
      induction i using Fin.cases <;> induction j using Fin.cases <;> simp [classify] at he
      all_goals simp [peek]

private theorem tag_clash {t : Task N M m} {p : Pair N M} (he : classify t = .requests p)
    (tags : ¬ (g.opcode p.1 = h.opcode p.2 ∧ g.query p.1 = h.query p.2)) :
    peek g t.1 ≠ peek h t.2 := by
  obtain ⟨l,r⟩ := classified he
  simpa [l,r,peek] using tags

private theorem response (g : UnitTable N m) (i : Fin N) (tag pl : Bool)
    (r : Except RequestTag TwoExitPoll.Result) (w : Word) :
    (r, FreeMonoid.of (event (g.opcode i) (g.query i) (tag,pl)) * w) ∈
      (action g.row (.jump i.succ)).outcomes ↔ (r,w) ∈ (action g.row (g.reply i tag pl)).outcomes := by
  rw [action_jump, UnitTable.row, Fin.cases_succ, UnitTable.requestRow, exchange_reply]
  have unit (x : ResidualAction N m) : unitAction (ResidualAction.toTransfer x) = x := by cases x <;> rfl
  cases tag <;> cases pl <;> simp only [arm, Bool.false_eq_true, ↓reduceIte, plan_stop, unit]

private def Follows (item : Item N M m) : Prop :=
  ∀ r w,
    ((r,item.word*w) ∈ (action g.row (a item.input)).outcomes ↔ (r,w) ∈ (action g.row item.task.1).outcomes) ∧
    ((r,item.word*w) ∈ (action h.row (b item.input)).outcomes ↔ (r,w) ∈ (action h.row item.task.2).outcomes)

private theorem follows_root (q : Bool) : Follows g h a b (root a b q) := by
  intro r w
  simp [root, Item.word]

private theorem follows_branch {item : Item N M m} {p : Pair N M} (he : classify item.task = .requests p)
    (tags : g.opcode p.1 = h.opcode p.2 ∧ g.query p.1 = h.query p.2)
    (followed : Follows g h a b item) (tag pl : Bool) : Follows g h a b (branch g h p item tag pl) := by
  obtain ⟨atL,atR⟩ := classified he
  intro r w
  let e := FreeMonoid.of (event (g.opcode p.1) (g.query p.1) (tag,pl))
  have word : (branch g h p item tag pl).word = item.word * e := by
    simp [Item.word, branch, e]
  have left := (followed r (e*w)).1.trans (atL ▸ response g p.1 tag pl r w)
  have right := (followed r (e*w)).2.trans
    (atR ▸ (show (r,e*w) ∈ (action h.row (.jump p.2.succ)).outcomes ↔
       (r,w) ∈ (action h.row (h.reply p.2 tag pl)).outcomes from by
      simpa [e,tags.1,tags.2] using response h p.2 tag pl r w))
  rw [word,mul_assoc]
  exact ⟨left,right⟩

private def ResultSpec : Result N M m → Prop
  | .accept => True
  | .exhausted => False
  | .mismatch item => Follows g h a b item ∧ peek g item.task.1 ≠ peek h item.task.2

private theorem run_spec (fuel : Nat) (seen : Finset (Pair N M)) (todo : List (Item N M m))
    (bound : todo.length + 4*(N*M-seen.card) ≤ fuel)
    (paths : ∀ i ∈ todo, Follows g h a b i) :
    ResultSpec g h a b (run g h fuel seen todo) := by
  induction fuel generalizing seen todo with
  | zero => cases todo with
    | nil => exact trivial
    | cons i rest => simp at bound
  | succ k ih =>
    cases todo with
    | nil => exact trivial
    | cons item rest =>
      have tail : ∀ i ∈ rest, Follows g h a b i := fun i hi => paths i (List.mem_cons_of_mem _ hi)
      have follows := paths item (by simp)
      rw [run]
      cases he : classify item.task with
      | clash => exact ⟨follows,clash_peek g h item.task he⟩
      | done => exact ih seen rest (bound_tail bound) tail
      | requests p =>
        by_cases old : p ∈ seen
        · simp only [ite_eq_left old]
          exact ih seen rest (bound_tail bound) tail
        · simp only [ite_eq_right old]
          split
          next tags =>
            apply ih _ _ (bound_schedule g h old bound)
            intro x hx
            rcases List.mem_append.1 hx with edge | restMem
            · simp only [schedule,List.mem_cons,List.not_mem_nil,or_false] at edge
              rcases edge with rfl | rfl | rfl | rfl
              all_goals exact follows_branch g h a b he tags follows _ _
            · exact tail x restMem
          next tags => exact ⟨follows,tag_clash g h he tags⟩

private theorem search_spec : ResultSpec g h a b (search g h a b) := by
  unfold search
  apply run_spec
  · simp
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> apply follows_root

private theorem witnessAt_spec {item : Item N M m} (paths : Follows g h a b item)
    (different : peek g item.task.1 ≠ peek h item.task.2) :
    ∃ w, witnessAt g h item = some w ∧ w.Distinguishes g h a b := by
  cases left : peek g item.task.1 with
  | none =>
    cases right : peek h item.task.2 with
    | none => exact (different (left.trans right.symm)).elim
    | some observed =>
      refine ⟨⟨item.input,item.word,observed,false⟩,by simp [witnessAt,left,right],?_⟩
      simp only [Witness.Distinguishes, Witness.DistinguishesRegions, Bool.false_eq_true, ite_false, UnitTable.enter, selected_observe]
      have word := paths observed.outcome 1
      rw [mul_one] at word
      rw [word.2, word.1, peek_spec, peek_spec, left, right]
      simp
  | some observed =>
    refine ⟨⟨item.input,item.word,observed,true⟩,by simp [witnessAt,left],?_⟩
    simp only [Witness.Distinguishes, Witness.DistinguishesRegions, ↓reduceIte, UnitTable.enter, selected_observe]
    have word := paths observed.outcome 1
    rw [mul_one] at word
    rw [word.1, word.2, peek_spec, peek_spec]
    exact ⟨left, fun right => different (left.trans right.symm)⟩

theorem rejection_witness_proof :
    compare g h a b = false ↔ ∃ w, counterexample g h a b = some w ∧ w.Distinguishes g h a b := by
  unfold compare counterexample
  have spec := search_spec g h a b
  cases he : search g h a b with
  | accept => simp [Result.isAccept]
  | exhausted =>
    rw [he] at spec
    exact (show False from spec).elim
  | mismatch i =>
    rw [he] at spec
    have hi : Follows g h a b i ∧ peek g i.task.1 ≠ peek h i.task.2 := spec
    exact ⟨fun _ => witnessAt_spec g h a b hi.1 hi.2,fun _ => rfl⟩

theorem witness_sound_proof {w : Witness m} (found : counterexample g h a b = some w) :
    w.Distinguishes g h a b := by
  have rejects : compare g h a b = false := by
    unfold counterexample at found
    unfold compare
    cases hs : search g h a b with
    | accept => simp [hs] at found
    | exhausted => simp [hs] at found
    | mismatch => rfl
  obtain ⟨result,e,h⟩ := (rejection_witness_proof g h a b).1 rejects
  have same := Option.some.inj (e.symm.trans found)
  exact same ▸ h

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check
