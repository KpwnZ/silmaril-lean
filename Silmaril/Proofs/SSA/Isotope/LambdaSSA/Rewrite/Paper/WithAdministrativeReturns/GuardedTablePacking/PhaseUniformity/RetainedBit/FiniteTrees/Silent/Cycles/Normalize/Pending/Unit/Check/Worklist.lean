module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.Check.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check

variable {N M m : Nat} (g : UnitTable N m) (h : UnitTable M m)

@[expose] def Ready (inspect : Task N M m → Step N M) (seen : Finset (Pair N M)) (t : Task N M m) : Prop :=
  inspect t = .done ∨ ∃ p ∈ seen, inspect t = .requests p

theorem aligned {seen : Finset (Pair N M)} {a : ResidualAction N m} {b : ResidualAction M m}
    (ready : Ready classify seen (a,b)) : ActionMatch (fun i j => (i,j) ∈ seen) a b := by
  cases a with
  | exit e v =>
    cases b with
    | jump j => simp [Ready,classify] at ready
    | exit e' v' =>
      by_cases eq : e = e' ∧ v = v'
      · obtain ⟨rfl,rfl⟩ := eq
        exact .exit _ _
      · simp [Ready,classify,eq] at ready
  | jump i =>
    cases b with
    | exit e' v' => simp [Ready,classify] at ready
    | jump j =>
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact .spin
      · simp [Ready,classify] at ready
      · simp [Ready,classify] at ready
      · exact .request _ _ (by simpa [Ready,classify] using ready)

private theorem classify_related {R : Fin N → Fin M → Prop} {a : ResidualAction N m} {b : ResidualAction M m}
    (rel : ActionMatch R a b) :
    classify (a,b) = .done ∨ ∃ i j, R i j ∧ classify (a,b) = .requests (i,j) := by
  cases rel with
  | spin => exact .inl rfl
  | exit => exact .inl (by simp [classify])
  | request i j rel => exact .inr ⟨i,j,rel,rfl⟩

private theorem reply_mem (p : Pair N M) (tag pl : Bool) :
    (g.reply p.1 tag pl, h.reply p.2 tag pl) ∈ replies g h p := by
  cases tag <;> cases pl <;> simp [replies]

private theorem replies_related {R : Fin N → Fin M → Prop} (p : Pair N M)
    (step : ∀ tag pl, ActionMatch R (g.reply p.1 tag pl) (h.reply p.2 tag pl))
    {t : Task N M m} (mem : t ∈ replies g h p) : ActionMatch R t.1 t.2 := by
  simp only [replies, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact step false false
  · exact step false true
  · exact step true false
  · exact step true true

private theorem scheduled_tasks (p : Pair N M) (item : Item N M m) :
    (schedule g h p item).map Item.task = replies g h p := rfl

private structure Certificate (inspect : Task N M m → Step N M) (seen : Finset (Pair N M)) (todo : List (Item N M m)) where
  final : Finset (Pair N M)
  extendsSeen : seen ⊆ final
  checked : ∀ t ∈ todo, Ready inspect final t.task
  expanded : ∀ p ∈ final, p ∉ seen →
    (g.opcode p.1 = h.opcode p.2 ∧ g.query p.1 = h.query p.2) ∧
    ∀ t ∈ replies g h p, Ready inspect final t

private def prepend {inspect : Task N M m → Step N M} {seen : Finset (Pair N M)} {todo : List (Item N M m)}
    (cert : Certificate g h inspect seen todo) (t : Item N M m) (ready : Ready inspect cert.final t.task) :
    Certificate g h inspect seen (t :: todo) where
  final := cert.final
  extendsSeen := cert.extendsSeen
  checked x mem := (List.mem_cons.1 mem).elim (fun eq => eq.symm ▸ ready) (cert.checked x)
  expanded := cert.expanded

private theorem run_sound (inspect : Task N M m → Step N M) (fuel : Nat) (seen : Finset (Pair N M)) (todo : List (Item N M m))
    (ok : (runWith inspect g h fuel seen todo).isAccept = true) : Nonempty (Certificate g h inspect seen todo) := by
  induction fuel generalizing seen todo with
  | zero =>
    cases todo with
    | nil => exact ⟨⟨seen,fun _ h => h,by simp,fun _ mem fresh => (fresh mem).elim⟩⟩
    | cons t rest => cases ok
  | succ k ih =>
    cases todo with
    | nil => exact ⟨⟨seen,fun _ h => h,by simp,fun _ mem fresh => (fresh mem).elim⟩⟩
    | cons t rest =>
      rw [runWith] at ok
      cases eq : inspect t.task with
      | clash => simp only [eq] at ok; cases ok
      | done =>
        simp only [eq] at ok
        obtain ⟨cert⟩ := ih seen rest ok
        exact ⟨prepend g h cert t (.inl eq)⟩
      | requests p =>
        simp only [eq] at ok
        by_cases old : p ∈ seen
        · rw [ite_eq_left old] at ok
          obtain ⟨cert⟩ := ih seen rest ok
          exact ⟨prepend g h cert t (.inr ⟨p,cert.extendsSeen old,eq⟩)⟩
        · rw [ite_eq_right old] at ok
          split at ok
          next tags =>
            obtain ⟨cert⟩ := ih (insert p seen) (schedule g h p t ++ rest) ok
            have incl : seen ⊆ cert.final := fun _ mem => cert.extendsSeen (Finset.mem_insert_of_mem mem)
            have stored : p ∈ cert.final := cert.extendsSeen (Finset.mem_insert_self _ _)
            refine ⟨⟨cert.final,incl,?_ ,?_⟩⟩
            · intro x mem
              rcases List.mem_cons.1 mem with eqxt | restMem
              · subst x
                exact .inr ⟨p,stored,eq⟩
              · exact cert.checked x (List.mem_append_right _ restMem)
            · intro x mem fresh
              by_cases same : x = p
              · subst x
                refine ⟨tags,fun task memReply => ?_⟩
                rw [← scheduled_tasks g h p t] at memReply
                obtain ⟨item,inSchedule,rfl⟩ := List.mem_map.1 memReply
                exact cert.checked item (List.mem_append_left _ inSchedule)
              · exact cert.expanded x mem (by simp [same,fresh])
          next => cases ok

theorem accepted_worklist_proof (inspect : Task N M m → Step N M)
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m)
    (ok : (searchWith inspect g h a b).isAccept = true) :
    ∃ seen : Finset (Pair N M),
      (∀ q, Ready inspect seen (a q,b q)) ∧
      ∀ p ∈ seen, (g.opcode p.1 = h.opcode p.2 ∧ g.query p.1 = h.query p.2) ∧
        ∀ tag pl, Ready inspect seen (g.reply p.1 tag pl,h.reply p.2 tag pl) := by
  obtain ⟨cert⟩ := run_sound g h inspect _ ∅ _ ok
  refine ⟨cert.final,?_,?_⟩
  · intro q
    exact cert.checked (root a b q) (by cases q <;> simp)
  · intro p mem
    obtain ⟨tags,arms⟩ := cert.expanded p mem (Finset.notMem_empty _)
    exact ⟨tags,fun tag pl => arms _ (reply_mem g h p tag pl)⟩

theorem accepted_relation_proof (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m)
    (ok : compare g h a b = true) :
    ∃ R : Fin N → Fin M → Prop,
      (∀ q, ActionMatch R (a q) (b q)) ∧
      ∀ i j, R i j → g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
        ∀ tag pl, ActionMatch R (g.reply i tag pl) (h.reply j tag pl) := by
  obtain ⟨seen,ready,closed⟩ := accepted_worklist_proof g h classify a b ok
  refine ⟨fun i j => (i,j) ∈ seen, fun q => aligned (ready q), ?_⟩
  intro i j rel
  obtain ⟨tags,arms⟩ := closed (i,j) rel
  exact ⟨tags.1,tags.2,fun tag pl => aligned (arms tag pl)⟩

theorem fresh_card (seen : Finset (Pair N M)) (p : Pair N M) (fresh : p ∉ seen) :
    seen.card < N*M := by
  have proper : seen ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _,fun eq => fresh (eq ▸ Finset.mem_univ p)⟩
  simpa using Finset.card_lt_card proper

theorem schedule_length (p : Pair N M) (item : Item N M m) : (schedule g h p item).length = 4 := rfl

theorem bound_tail {fuel : Nat} {seen : Finset (Pair N M)} {item : Item N M m}
    {rest : List (Item N M m)} (bound : (item :: rest).length + 4*(N*M-seen.card) ≤ fuel+1) :
    rest.length + 4*(N*M-seen.card) ≤ fuel := by
  simp only [List.length_cons] at bound
  omega

theorem bound_schedule {fuel : Nat} {seen : Finset (Pair N M)} {item : Item N M m}
    {rest : List (Item N M m)} {p : Pair N M} (fresh : p ∉ seen)
    (bound : (item :: rest).length + 4*(N*M-seen.card) ≤ fuel+1) :
    (schedule g h p item ++ rest).length + 4*(N*M-(insert p seen).card) ≤ fuel := by
  rw [List.length_append, schedule_length, Finset.card_insert_of_notMem fresh]
  have lt := fresh_card seen p fresh
  simp only [List.length_cons] at bound
  omega

private theorem run_complete {R : Fin N → Fin M → Prop}
    (step : ∀ i j, R i j → g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
      ∀ tag pl, ActionMatch R (g.reply i tag pl) (h.reply j tag pl))
    (fuel : Nat) (seen : Finset (Pair N M)) (todo : List (Item N M m))
    (bound : todo.length + 4*(N*M-seen.card) ≤ fuel)
    (coherent : ∀ t ∈ todo, ActionMatch R t.task.1 t.task.2) : (run g h fuel seen todo).isAccept = true := by
  unfold run
  induction fuel generalizing seen todo with
  | zero =>
    cases todo with
    | nil => rfl
    | cons t rest => simp at bound
  | succ k ih =>
    cases todo with
    | nil => rfl
    | cons t rest =>
      have rel := classify_related (coherent t (by simp))
      have tail : ∀ x ∈ rest, ActionMatch R x.task.1 x.task.2 :=
        fun x mem => coherent x (List.mem_cons_of_mem _ mem)
      have fits := bound_tail bound
      rcases rel with eq | ⟨i,j,rel,eq⟩
      · rw [runWith, eq]
        exact ih seen rest fits tail
      · by_cases old : (i,j) ∈ seen
        · simpa only [runWith, eq, ite_eq_left old] using ih seen rest fits tail
        · have tags : g.opcode i = h.opcode j ∧ g.query i = h.query j := ⟨(step i j rel).1,(step i j rel).2.1⟩
          simp only [runWith, eq, ite_eq_right old, ite_eq_left tags]
          apply ih
          · exact bound_schedule g h old bound
          · intro x mem
            rcases List.mem_append.1 mem with reply | remain
            · apply replies_related g h (i,j) (step i j rel).2.2
              rw [← scheduled_tasks g h (i,j) t]
              exact List.mem_map_of_mem reply
            · exact tail x remain

theorem complete_of_relation_proof {R : Fin N → Fin M → Prop}
    (a : Bool → ResidualAction N m) (b : Bool → ResidualAction M m)
    (roots : ∀ q, ActionMatch R (a q) (b q))
    (step : ∀ i j, R i j → g.opcode i = h.opcode j ∧ g.query i = h.query j ∧
      ∀ tag pl, ActionMatch R (g.reply i tag pl) (h.reply j tag pl)) :
    compare g h a b = true := by
  unfold compare search searchWith
  apply run_complete g h step
  · simp
  · intro x mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact roots false
    · exact roots true

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check
