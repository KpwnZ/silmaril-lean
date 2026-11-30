module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Scheduler

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent

variable {Expr Value State : Type}
variable {step targetStep sourceStep : Step Expr Value State}
variable {observe : Value → Value → Prop}

private theorem lookupBound {α : Type} {xs : List α} {i : Nat} {x : α}
    (lookup : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp lookup).choose

private theorem stepsAppend {a b c : Pool Expr Value State} {is js : List Nat}
    (first : PoolSteps step a is b) (last : PoolSteps step b js c) :
    PoolSteps step a (is ++ js) c := by
  induction first with
  | refl => exact last
  | cons head _ ih => exact .cons head (ih last)

private theorem safeAfter {a b : Pool Expr Value State} {is : List Nat}
    (run : PoolSteps step a is b) (safe : PoolSafe step a) : PoolSafe step b := by
  intro _ _ later _ _ lookup
  exact safe (stepsAppend run later) lookup

private theorem lengthAfter {a b : Pool Expr Value State} {is : List Nat}
    (run : PoolSteps step a is b) : b.threads.length = a.threads.length := by
  induction run with
  | refl => rfl
  | cons head _ ih =>
    cases head
    simpa [Pool.replace] using ih

private theorem lookupAfter {a b : Pool Expr Value State} {is : List Nat} {i : Nat}
    (run : PoolSteps step a is b) (absent : i ∉ is) : b.threads[i]? = a.threads[i]? := by
  induction run with
  | refl => rfl
  | cons head _ ih =>
    simp only [List.mem_cons, not_or] at absent
    rw [ih absent.2]
    cases head
    simp [Pool.replace, Ne.symm absent.1]

private theorem peerExists {target source : Pool Expr Value State} {i : Nat}
    {t : Thread Expr Value} (len : target.threads.length = source.threads.length)
    (lookup : target.threads[i]? = some t) : ∃ s, source.threads[i]? = some s := by
  have bound := len ▸ lookupBound lookup
  exact ⟨_, List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩⟩

private theorem replaceLookup {pool : Pool Expr Value State} {i : Nat}
    {before after : Thread Expr Value} {state : State} (lookup : pool.threads[i]? = some before) :
    (pool.replace i after state).threads[i]? = some after :=
  List.getElem?_set_self (lookupBound lookup)

private theorem relatedReplace (sim : LocalSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} {i : Nat} {t s t' s' : Thread Expr Value}
    {stateT stateS : State} (related : sim.Related target source)
    (lookupT : target.threads[i]? = some t) (lookupS : source.threads[i]? = some s)
    (state : sim.stateRel stateT stateS (source.threads.set i s'))
    (slot : sim.threadRel i t' s') :
    sim.Related (target.replace i t' stateT) (source.replace i s' stateS) := by
  refine ⟨state, by simpa [Pool.replace] using related.2.1, ?_⟩
  intro j a b atT atS
  by_cases same : i = j
  · subst j
    rw [replaceLookup lookupT] at atT
    rw [replaceLookup lookupS] at atS
    cases atT
    cases atS
    exact slot
  · exact related.2.2 j a b (by simpa [Pool.replace, same] using atT)
      (by simpa [Pool.replace, same] using atS)

private theorem replaceSelf {pool : Pool Expr Value State} {i : Nat} {t : Thread Expr Value}
    (lookup : pool.threads[i]? = some t) : pool.replace i t pool.state = pool := by
  obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp lookup
  rcases pool with ⟨threads, state⟩
  simp only [Pool.replace, Pool.mk.injEq, and_true]
  exact eq ▸ List.set_getElem_self bound

private def slotRank (sim : LocalSimulation targetStep sourceStep observe)
    (target source : Pool Expr Value State) (i : Nat) : Nat :=
  match target.threads[i]?, source.threads[i]? with
  | some t, some s => sim.rank i t s
  | _, _ => 0

private theorem matchStep (sim : LocalSimulation targetStep sourceStep observe)
    {target source next : Pool Expr Value State} {i : Nat}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (run : PoolStep targetStep target i next) :
    ∃ n last, PoolSteps sourceStep source (List.replicate n i) last ∧ sim.Related next last ∧
      ∀ j, j ∉ List.replicate n i →
        slotRank sim next last j ≤ slotRank sim target source j ∧
        (j = i → slotRank sim next last j < slotRank sim target source j) := by
  cases run with
  | @run _ nextThread nextState lookupT head =>
    obtain ⟨peer, lookupS⟩ := peerExists related.2.1 lookupT
    obtain ⟨n, peer', state', steps, stateRel, threadRel, decreases⟩ :=
      sim.matchStep related.1 lookupS safe (related.2.2 _ _ _ lookupT lookupS) head
    refine ⟨n, _, steps.toPool lookupS, relatedReplace sim related lookupT lookupS stateRel
      threadRel, ?_⟩
    intro j absent
    by_cases same : j = i
    · subst j
      have zero : n = 0 := by simpa using absent
      have lt := decreases zero
      simp only [slotRank, lookupT, lookupS, replaceLookup lookupT, replaceLookup lookupS]
      exact ⟨Nat.le_of_lt lt, fun _ => lt⟩
    · have eq : slotRank sim (target.replace i nextThread nextState) (source.replace i peer' state') j =
          slotRank sim target source j := by
        simp [slotRank, Pool.replace, Ne.symm same]
      exact ⟨Nat.le_of_eq eq, fun h => (same h).elim⟩

private theorem matchSteps (sim : LocalSimulation targetStep sourceStep observe)
    {target source last : Pool Expr Value State} {is : List Nat}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (run : PoolSteps targetStep target is last) :
    ∃ js last', PoolSteps sourceStep source js last' ∧ sim.Related last last' ∧
      ∀ j, j ∉ js → slotRank sim last last' j ≤ slotRank sim target source j ∧
        (j ∈ is → slotRank sim last last' j < slotRank sim target source j) := by
  induction run generalizing source with
  | refl => exact ⟨[], source, .refl, related, fun _ _ => ⟨Nat.le_refl _, by simp⟩⟩
  | @cons _ _ _ i is head _ ih =>
    obtain ⟨n, middle, first, related', rankFirst⟩ := matchStep sim related safe head
    obtain ⟨js, last', rest, related'', rankRest⟩ := ih related' (safeAfter first safe)
    refine ⟨_, last', stepsAppend first rest, related'', ?_⟩
    intro j absent
    have a := rankFirst j (fun h => absent (List.mem_append_left js h))
    have b := rankRest j (fun h => absent (List.mem_append_right _ h))
    refine ⟨Nat.le_trans b.1 a.1, ?_⟩
    intro selected
    rcases List.mem_cons.mp selected with same | later
    · exact Nat.lt_of_le_of_lt b.1 (a.2 same)
    · exact Nat.lt_of_lt_of_le (b.2 later) a.1

private theorem scheduledBound {a b : Pool Expr Value State} {is : List Nat} {i : Nat}
    (run : PoolSteps step a is b) (mem : i ∈ is) : i < a.threads.length := by
  induction run with
  | refl => simp at mem
  | cons first _ ih =>
    have len := lengthAfter (PoolSteps.cons first PoolSteps.refl)
    rcases List.mem_cons.mp mem with same | later
    · subst i
      cases first with
      | run lookup _ => exact lookupBound lookup
    · simpa only [len] using ih later

private theorem sumLe {is : List Nat} {a b : Nat → Nat} (le : ∀ i ∈ is, a i ≤ b i) :
    (is.map a).sum ≤ (is.map b).sum := by
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    exact Nat.add_le_add (le i (by simp)) (ih fun j h => le j (List.mem_cons_of_mem _ h))

private theorem sumLt {is : List Nat} {a b : Nat → Nat}
    (le : ∀ i ∈ is, a i ≤ b i) (lt : ∃ i ∈ is, a i < b i) :
    (is.map a).sum < (is.map b).sum := by
  induction is with
  | nil => simp at lt
  | cons i is ih =>
    have leHead := le i (by simp)
    have leTail : ∀ j ∈ is, a j ≤ b j := fun j h => le j (List.mem_cons_of_mem _ h)
    obtain ⟨j, mem, strict⟩ := lt
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with same | later
    · subst j
      exact Nat.add_lt_add_of_lt_of_le strict (sumLe leTail)
    · exact Nat.add_lt_add_of_le_of_lt leHead (ih leTail ⟨j, later, strict⟩)

private def totalRank (sim : LocalSimulation targetStep sourceStep observe)
    (target source : Pool Expr Value State) : Nat :=
  ((List.range target.threads.length).map (slotRank sim target source)).sum

private theorem forceProgress (sim : LocalSimulation targetStep sourceStep observe)
    {initial : Pool Expr Value State} (target : ScheduledRun targetStep initial)
    {k : Nat} {source : Pool Expr Value State} (related : sim.Related (target.pool k) source)
    (safe : PoolSafe sourceStep source) :
    ∃ l js last, PoolSteps sourceStep source js last ∧ js ≠ [] ∧
      sim.Related (target.pool l) last := by
  obtain ⟨js, last, run, related', ranks⟩ := matchSteps sim related safe (target.steps k)
  by_cases empty : js = []
  · subst js
    have decrease : totalRank sim (target.pool (k + 1)) last <
        totalRank sim (target.pool k) source := by
      unfold totalRank
      rw [lengthAfter (target.steps k)]
      apply sumLt (fun i _ => (ranks i (by simp)).1)
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (target.nonempty k)
      exact ⟨i, List.mem_range.mpr (scheduledBound (target.steps k) hi), (ranks i (by simp)).2 hi⟩
    obtain ⟨l, js, result, later, nonempty, related''⟩ :=
      forceProgress sim target related' (safeAfter run safe)
    exact ⟨l, js, result, by simpa using stepsAppend run later, nonempty, related''⟩
  · exact ⟨k + 1, js, last, run, empty, related'⟩
termination_by totalRank sim (target.pool k) source

private theorem forceSlot (sim : LocalSimulation targetStep sourceStep observe)
    (finish : sim.FramedFinish) {initial : Pool Expr Value State}
    (target : ScheduledRun targetStep initial) (fair : target.Fair)
    {k i : Nat} {source : Pool Expr Value State} (related : sim.Related (target.pool k) source)
    (safe : PoolSafe sourceStep source) (active : source.Active i) :
    ∃ l js last, PoolSteps sourceStep source js last ∧ i ∈ js ∧
      sim.Related (target.pool l) last := by
  obtain ⟨e, lookupS⟩ := active
  obtain ⟨peer, lookupT⟩ := peerExists related.2.1.symm lookupS
  cases peer with
  | inr value =>
    obtain ⟨n, value', state', localRun, stateRel, threadRel⟩ :=
      finish related safe lookupT lookupS
    have positive : n ≠ 0 := by
      intro zero
      subst n
      cases localRun
    refine ⟨k, _, _, localRun.toPool lookupS, by simpa, ?_⟩
    have preserved := relatedReplace sim related lookupT lookupS stateRel threadRel
    rwa [replaceSelf lookupT] at preserved
  | inl expr =>
    have selected := fair k i ⟨expr, lookupT⟩
    obtain ⟨js, last, run, related', ranks⟩ := matchSteps sim related safe (target.steps k)
    by_cases mem : i ∈ js
    · exact ⟨k + 1, js, last, run, mem, related'⟩
    · have decrease := (ranks i mem).2 selected
      have active' : last.Active i := ⟨e, (lookupAfter run mem).trans lookupS⟩
      obtain ⟨l, later, result, laterRun, selected', related''⟩ :=
        forceSlot sim finish target fair related' (safeAfter run safe) active'
      exact ⟨l, js ++ later, result, stepsAppend run laterRun,
        List.mem_append_right _ selected', related''⟩
termination_by slotRank sim (target.pool k) source i

private theorem coverSlots (sim : LocalSimulation targetStep sourceStep observe)
    (finish : sim.FramedFinish) {initial : Pool Expr Value State}
    (target : ScheduledRun targetStep initial) (fair : target.Fair)
    {k : Nat} {source start : Pool Expr Value State} {done : List Nat}
    (related : sim.Related (target.pool k) source) (safe : PoolSafe sourceStep start)
    (run : PoolSteps sourceStep start done source) (slots : List Nat) :
    ∃ l js last, PoolSteps sourceStep start js last ∧ js ≠ [] ∧
      sim.Related (target.pool l) last ∧
      (∀ i ∈ done, i ∈ js) ∧ (∀ i ∈ slots, start.Active i → i ∈ js) := by
  classical
  induction slots generalizing k source done with
  | nil =>
    by_cases empty : done = []
    · obtain ⟨l, js, last, later, positive, related'⟩ :=
        forceProgress sim target related (safeAfter run safe)
      exact ⟨l, done ++ js, last, stepsAppend run later, by simpa [empty],
        related', fun _ h => List.mem_append_left _ h, by simp⟩
    · exact ⟨k, done, source, run, empty, related, fun _ h => h, by simp⟩
  | cons i slots ih =>
    by_cases needed : start.Active i ∧ i ∉ done
    · obtain ⟨e, atStart⟩ := needed.1
      have active : source.Active i := ⟨e, (lookupAfter run needed.2).trans atStart⟩
      obtain ⟨_, later, middle, steps, selected, related'⟩ :=
        forceSlot sim finish target fair related (safeAfter run safe) active
      obtain ⟨l, js, last, allSteps, positive, related'', includes, covered⟩ :=
        ih related' (stepsAppend run steps)
      refine ⟨l, js, last, allSteps, positive, related'', ?_, ?_⟩
      · exact fun j h => includes j (List.mem_append_left later h)
      · intro j mem activeJ
        rcases List.mem_cons.mp mem with same | laterJ
        · subst j
          exact includes i (List.mem_append_right done selected)
        · exact covered j laterJ activeJ
    · obtain ⟨l, js, last, allSteps, positive, related', includes, covered⟩ := ih related run
      refine ⟨l, js, last, allSteps, positive, related', includes, ?_⟩
      intro j mem activeJ
      rcases List.mem_cons.mp mem with same | laterJ
      · subst j
        exact includes i (Classical.byContradiction fun absent => needed ⟨activeJ, absent⟩)
      · exact covered j laterJ activeJ

private theorem buildRun {initial : Pool Expr Value State}
    {Inv : Pool Expr Value State → Prop} {Q : Pool Expr Value State → List Nat → Prop}
    (seed : Inv initial)
    (advance : ∀ source, Inv source → ∃ js last,
      PoolSteps step source js last ∧ js ≠ [] ∧ Inv last ∧ Q source js) :
    ∃ run : ScheduledRun step initial, ∀ n, Q (run.pool n) (run.schedule n) := by
  let witness (source : {p // Inv p}) := advance source.val source.property
  let schedule (source : {p // Inv p}) := (witness source).choose
  let result (source : {p // Inv p}) := (witness source).choose_spec
  let next (source : {p // Inv p}) : {p // Inv p} :=
    ⟨(result source).choose, (result source).choose_spec.2.2.1⟩
  let pools : Nat → {p // Inv p} := Nat.rec ⟨initial, seed⟩ fun _ source => next source
  exact ⟨⟨fun n => (pools n).val, fun n => schedule (pools n), rfl,
    fun n => (result (pools n)).choose_spec.1,
    fun n => (result (pools n)).choose_spec.2.1⟩,
    fun n => (result (pools n)).choose_spec.2.2.2⟩

theorem match_divergence (sim : LocalSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} (related : sim.Related target source)
    (safe : PoolSafe sourceStep source) (run : ScheduledRun targetStep target) :
    Nonempty (ScheduledRun sourceStep source) := by
  let Inv := fun last => PoolSafe sourceStep last ∧ ∃ k, sim.Related (run.pool k) last
  have seed : Inv source := ⟨safe, 0, by simpa only [run.start] using related⟩
  obtain ⟨matched, _⟩ := buildRun (step := sourceStep) (Q := fun _ _ => True) seed (by
    rintro start ⟨safe', k, rel⟩
    obtain ⟨l, js, last, steps, positive, rel'⟩ := forceProgress sim run rel safe'
    exact ⟨js, last, steps, positive, ⟨safeAfter steps safe', l, rel'⟩, trivial⟩)
  exact ⟨matched⟩

theorem match_fair_divergence (sim : LocalSimulation targetStep sourceStep observe)
    (finish : sim.FramedFinish) {target source : Pool Expr Value State}
    (related : sim.Related target source) (safe : PoolSafe sourceStep source)
    (diverges : FairDiverges targetStep target) : FairDiverges sourceStep source := by
  obtain ⟨run, fair⟩ := diverges
  let Inv := fun last => PoolSafe sourceStep last ∧ ∃ k, sim.Related (run.pool k) last
  have seed : Inv source := ⟨safe, 0, by simpa only [run.start] using related⟩
  apply buildRun (step := sourceStep) (Q := fun pool js => ∀ i, pool.Active i → i ∈ js) seed
  rintro start ⟨safe', _, rel⟩
  obtain ⟨l, js, last, steps, positive, rel', _, covered⟩ :=
    coverSlots sim finish run fair rel safe' .refl (List.range start.threads.length)
  exact ⟨js, last, steps, positive, ⟨safeAfter steps safe', l, rel'⟩,
    fun i active => covered i (List.mem_range.mpr (lookupBound active.choose_spec)) active⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Scheduler
