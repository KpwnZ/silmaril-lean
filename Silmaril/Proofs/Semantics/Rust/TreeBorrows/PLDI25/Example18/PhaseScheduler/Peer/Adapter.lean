module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter

variable {Expr Value State : Type}
variable {step targetStep sourceStep : Step Expr Value State}
variable {observe : Nat → Pool Expr Value State → Value → Pool Expr Value State → Value → Prop}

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

theorem matchSteps (sim : PoolSimulation targetStep sourceStep observe)
    {target source last : Pool Expr Value State} {is : List Nat}
    (related : sim.related target source) (safe : PoolSafe sourceStep source)
    (run : PoolSteps targetStep target is last) :
    ∃ js last', PoolSteps sourceStep source js last' ∧ sim.related last last' ∧ MatchesSchedule is js ∧
      ∀ j, j ∉ js → sim.rank last last' j ≤ sim.rank target source j ∧
        (j ∈ is → sim.rank last last' j < sim.rank target source j) := by
  induction run generalizing source with
  | refl => exact ⟨[], source, .refl, related, .nil, fun _ _ => ⟨Nat.le_refl _, by simp⟩⟩
  | @cons _ _ _ i is head _ ih =>
    obtain ⟨n, middle, first, related', rankFirst⟩ := sim.matchStep related safe head
    obtain ⟨js, last', rest, related'', aligned, rankRest⟩ := ih related' (safeAfter first safe)
    refine ⟨_, last', stepsAppend first rest, related'', .cons n aligned, ?_⟩
    intro j absent
    have a := rankFirst j (fun h => absent (List.mem_append_left js h))
    have b := rankRest j (fun h => absent (List.mem_append_right _ h))
    refine ⟨Nat.le_trans b.1 a.1, ?_⟩
    intro selected
    rcases List.mem_cons.mp selected with same | later
    · exact Nat.lt_of_le_of_lt b.1 (a.2 same)
    · exact Nat.lt_of_lt_of_le (b.2 later) a.1

theorem targetSafe (sim : PoolSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State}
    (related : sim.related target source) (safe : PoolSafe sourceStep source) :
    PoolSafe targetStep target := by
  intro _ _ targetRun _ _ atTarget
  obtain ⟨_, _, sourceRun, final, _, _⟩ := matchSteps sim related safe targetRun
  exact sim.progress final (safeAfter sourceRun safe) atTarget

theorem matchReturn (sim : PoolSimulation targetStep sourceStep observe)
    {target source last : Pool Expr Value State} {is : List Nat} {i : Nat} {v : Value}
    (related : sim.related target source) (safe : PoolSafe sourceStep source)
    (run : PoolSteps targetStep target is last) (result : last.threads[i]? = some (.inr v)) :
    ∃ js n last' w, MatchesSchedule is js ∧
      PoolSteps sourceStep source (js ++ List.replicate n i) last' ∧
      sim.related last last' ∧ last'.threads[i]? = some (.inr w) ∧ observe i last v last' w := by
  obtain ⟨js, middle, matched, final, aligned, _⟩ := matchSteps sim related safe run
  have middleSafe : PoolSafe sourceStep middle := safeAfter matched safe
  obtain ⟨peer, lookup⟩ := peerExists (sim.length final) result
  cases peer with
  | inr w =>
    exact ⟨js, 0, middle, w, aligned, by simpa using matched, final, lookup,
      sim.observeResult final middleSafe result lookup⟩
  | inl e =>
    obtain ⟨n, last', w, _, tail, completed, returned⟩ := sim.finish final middleSafe result lookup
    exact ⟨js, n, last', w, aligned, stepsAppend matched tail, completed, returned,
      sim.observeResult completed (safeAfter tail middleSafe) result returned⟩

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

private def totalRank (sim : PoolSimulation targetStep sourceStep observe)
    (target source : Pool Expr Value State) : Nat :=
  ((List.range target.threads.length).map (sim.rank target source)).sum

private theorem appendMatches {xs ys us vs : List Nat}
    (first : MatchesSchedule xs ys) (tail : MatchesSchedule us vs) :
    MatchesSchedule (xs ++ us) (ys ++ vs) := by
  induction first with
  | nil => exact tail
  | cons n _ ih =>
    simpa only [List.cons_append, List.append_assoc] using MatchesSchedule.cons n ih

private inductive MatchedRounds (schedule : Nat → List Nat) (mayFinish : Prop) :
    Nat → List Nat → Nat → Prop where
  | nil (k : Nat) : MatchedRounds schedule mayFinish k [] k
  | round {k l : Nat} {js rest : List Nat} :
      MatchesSchedule (schedule k) js → MatchedRounds schedule mayFinish (k + 1) rest l →
      MatchedRounds schedule mayFinish k (js ++ rest) l
  | finish {k l n i : Nat} {rest : List Nat} :
      mayFinish → MatchedRounds schedule mayFinish k rest l →
      MatchedRounds schedule mayFinish k (List.replicate n i ++ rest) l

private theorem MatchedRounds.append {schedule : Nat → List Nat} {mayFinish : Prop}
    {k l m : Nat} {js more : List Nat}
    (first : MatchedRounds schedule mayFinish k js l)
    (last : MatchedRounds schedule mayFinish l more m) :
    MatchedRounds schedule mayFinish k (js ++ more) m := by
  induction first with
  | nil => exact last
  | round aligned _ ih =>
    simpa only [List.append_assoc] using MatchedRounds.round aligned (ih last)
  | finish allowed _ ih =>
    simpa only [List.append_assoc] using MatchedRounds.finish allowed (ih last)

private theorem MatchedRounds.align {schedule : Nat → List Nat} {k l : Nat} {js : List Nat}
    (matched : MatchedRounds schedule False k js l) :
    ∃ count, l = k + count ∧ MatchesSchedule (roundSchedule schedule k count) js := by
  induction matched with
  | nil => exact ⟨0, rfl, .nil⟩
  | @round k l js rest first _ ih =>
    obtain ⟨count, index, tail⟩ := ih
    exact ⟨count + 1, by omega, appendMatches first tail⟩
  | finish impossible => exact impossible.elim

private theorem forceProgress (sim : PoolSimulation targetStep sourceStep observe)
    {initial : Pool Expr Value State} (target : ScheduledRun targetStep initial)
    {mayFinish : Prop} {k : Nat} {source : Pool Expr Value State} (related : sim.related (target.pool k) source)
    (safe : PoolSafe sourceStep source) :
    ∃ l js last, PoolSteps sourceStep source js last ∧ js ≠ [] ∧
      sim.related (target.pool l) last ∧ MatchedRounds target.schedule mayFinish k js l := by
  obtain ⟨js, last, run, related', aligned, ranks⟩ := matchSteps sim related safe (target.steps k)
  by_cases empty : js = []
  · subst js
    have decrease : totalRank sim (target.pool (k + 1)) last <
        totalRank sim (target.pool k) source := by
      unfold totalRank
      rw [lengthAfter (target.steps k)]
      apply sumLt (fun i _ => (ranks i (by simp)).1)
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (target.nonempty k)
      exact ⟨i, List.mem_range.mpr (scheduledBound (target.steps k) hi), (ranks i (by simp)).2 hi⟩
    obtain ⟨l, js, result, later, nonempty, related'', rounds⟩ :=
      forceProgress sim target (mayFinish := mayFinish) related' (safeAfter run safe)
    exact ⟨l, js, result, by simpa using stepsAppend run later, nonempty, related'',
      by simpa using MatchedRounds.round aligned rounds⟩
  · exact ⟨k + 1, js, last, run, empty, related', by simpa using MatchedRounds.round aligned (.nil (k + 1))⟩
termination_by totalRank sim (target.pool k) source

private theorem forceSlot (sim : PoolSimulation targetStep sourceStep observe)
    {initial : Pool Expr Value State}
    (target : ScheduledRun targetStep initial) (fair : target.Fair)
    {mayFinish : Prop}
    (allowFinish : sim.SynchronousReturns ∨ mayFinish)
    {k i : Nat} {source : Pool Expr Value State} (related : sim.related (target.pool k) source)
    (safe : PoolSafe sourceStep source) (active : source.Active i) :
    ∃ l js last, PoolSteps sourceStep source js last ∧ i ∈ js ∧
      sim.related (target.pool l) last ∧ MatchedRounds target.schedule mayFinish k js l := by
  obtain ⟨e, lookupS⟩ := active
  obtain ⟨peer, lookupT⟩ := peerExists (sim.length related).symm lookupS
  cases peer with
  | inr value =>
    obtain ⟨n, last, _, positive, steps, after, _⟩ := sim.finish related safe lookupT lookupS
    have allowed : mayFinish := allowFinish.elim (fun sync => (sync related lookupT lookupS).elim) id
    exact ⟨k, _, last, steps, by simpa using positive, after,
      by simpa using MatchedRounds.finish allowed (.nil k) (n := n) (i := i)⟩
  | inl expr =>
    have selected := fair k i ⟨expr, lookupT⟩
    obtain ⟨js, last, run, related', aligned, ranks⟩ := matchSteps sim related safe (target.steps k)
    by_cases mem : i ∈ js
    · exact ⟨k + 1, js, last, run, mem, related', by simpa using MatchedRounds.round aligned (.nil (k + 1))⟩
    · have decrease := (ranks i mem).2 selected
      have active' : last.Active i := ⟨e, (lookupAfter run mem).trans lookupS⟩
      obtain ⟨l, later, result, laterRun, selected', related'', rounds⟩ :=
        forceSlot sim target fair allowFinish related' (safeAfter run safe) active'
      exact ⟨l, js ++ later, result, stepsAppend run laterRun,
        List.mem_append_right _ selected', related'', .round aligned rounds⟩
termination_by sim.rank (target.pool k) source i

private theorem coverSlots (sim : PoolSimulation targetStep sourceStep observe)
    {initial : Pool Expr Value State}
    (target : ScheduledRun targetStep initial) (fair : target.Fair)
    {mayFinish : Prop} (allowFinish : sim.SynchronousReturns ∨ mayFinish)
    {first k : Nat} {source start : Pool Expr Value State} {done : List Nat}
    (related : sim.related (target.pool k) source) (safe : PoolSafe sourceStep start)
    (run : PoolSteps sourceStep start done source)
    (rounds : MatchedRounds target.schedule mayFinish first done k) (slots : List Nat) :
    ∃ l js last, PoolSteps sourceStep start js last ∧ js ≠ [] ∧
      sim.related (target.pool l) last ∧
      (∀ i ∈ done, i ∈ js) ∧ (∀ i ∈ slots, start.Active i → i ∈ js) ∧
      MatchedRounds target.schedule mayFinish first js l := by
  classical
  induction slots generalizing k source done with
  | nil =>
    by_cases empty : done = []
    · obtain ⟨l, js, last, later, positive, related', tail⟩ :=
        forceProgress sim target (mayFinish := mayFinish) related (safeAfter run safe)
      exact ⟨l, done ++ js, last, stepsAppend run later, by simpa [empty],
        related', fun _ h => List.mem_append_left _ h, by simp, rounds.append tail⟩
    · exact ⟨k, done, source, run, empty, related, fun _ h => h, by simp, rounds⟩
  | cons i slots ih =>
    by_cases needed : start.Active i ∧ i ∉ done
    · obtain ⟨e, atStart⟩ := needed.1
      have active : source.Active i := ⟨e, (lookupAfter run needed.2).trans atStart⟩
      obtain ⟨_, later, middle, steps, selected, related', laterRounds⟩ :=
        forceSlot sim target fair allowFinish related (safeAfter run safe) active
      obtain ⟨l, js, last, allSteps, positive, related'', includes, covered, trace⟩ :=
        ih related' (stepsAppend run steps) (rounds.append laterRounds)
      refine ⟨l, js, last, allSteps, positive, related'', ?_, ?_, trace⟩
      · exact fun j h => includes j (List.mem_append_left later h)
      · intro j mem activeJ
        rcases List.mem_cons.mp mem with same | laterJ
        · subst j
          exact includes i (List.mem_append_right done selected)
        · exact covered j laterJ activeJ
    · obtain ⟨l, js, last, allSteps, positive, related', includes, covered, trace⟩ := ih related run rounds
      refine ⟨l, js, last, allSteps, positive, related', includes, ?_, trace⟩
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

theorem match_divergence (sim : PoolSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} (related : sim.related target source)
    (safe : PoolSafe sourceStep source) (run : ScheduledRun targetStep target) :
    Nonempty (ScheduledRun sourceStep source) := by
  let Inv := fun last => PoolSafe sourceStep last ∧ ∃ k, sim.related (run.pool k) last
  have seed : Inv source := ⟨safe, 0, by simpa only [run.start] using related⟩
  obtain ⟨matched, _⟩ := buildRun (step := sourceStep) (Q := fun _ _ => True) seed (by
    rintro start ⟨safe', k, rel⟩
    obtain ⟨l, js, last, steps, positive, rel', _⟩ := forceProgress sim run (mayFinish := True) rel safe'
    exact ⟨js, last, steps, positive, ⟨safeAfter steps safe', l, rel'⟩, trivial⟩)
  exact ⟨matched⟩

private structure FairRound (sim : PoolSimulation targetStep sourceStep observe)
    {target : Pool Expr Value State} (targetRun : ScheduledRun targetStep target)
    (mayFinish : Prop) (k : Nat) (source : Pool Expr Value State) where
  nextIndex : Nat
  schedule : List Nat
  nextPool : Pool Expr Value State
  steps : PoolSteps sourceStep source schedule nextPool
  nonempty : schedule ≠ []
  related : sim.related (targetRun.pool nextIndex) nextPool
  fair : ∀ i, source.Active i → i ∈ schedule
  matched : MatchedRounds targetRun.schedule mayFinish k schedule nextIndex

private theorem matchFairRounds (sim : PoolSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} {mayFinish : Prop}
    (allowFinish : sim.SynchronousReturns ∨ mayFinish)
    (related : sim.related target source) (safe : PoolSafe sourceStep source)
    (targetRun : ScheduledRun targetStep target) (fair : targetRun.Fair) :
    ∃ run : ScheduledRun sourceStep source, run.Fair ∧ ∃ index : Nat → Nat, index 0 = 0 ∧
      (∀ n, sim.related (targetRun.pool (index n)) (run.pool n)) ∧
      ∀ n, MatchedRounds targetRun.schedule mayFinish (index n) (run.schedule n) (index (n + 1)) := by
  let Config := {c : Nat × Pool Expr Value State //
    PoolSafe sourceStep c.2 ∧ sim.related (targetRun.pool c.1) c.2}
  let seed : Config := ⟨(0, source), safe, by simpa only [targetRun.start] using related⟩
  have canAdvance (c : Config) : Nonempty (FairRound sim targetRun mayFinish c.val.1 c.val.2) := by
    obtain ⟨nextIndex, schedule, nextPool, steps, positive, after, _, covered, trace⟩ :=
      coverSlots sim targetRun fair allowFinish c.property.2 c.property.1
        PoolSteps.refl (.nil c.val.1) (List.range c.val.2.threads.length)
    exact ⟨⟨nextIndex, schedule, nextPool, steps, positive, after,
      fun i active => covered i (List.mem_range.mpr (lookupBound active.choose_spec)) active, trace⟩⟩
  let advance (c : Config) := Classical.choice (canAdvance c)
  let next (c : Config) : Config :=
    ⟨((advance c).nextIndex, (advance c).nextPool),
      safeAfter (advance c).steps c.property.1, (advance c).related⟩
  let configs : Nat → Config := Nat.rec seed fun _ c => next c
  let run : ScheduledRun sourceStep source :=
    ⟨fun n => (configs n).val.2, fun n => (advance (configs n)).schedule, rfl,
      fun n => (advance (configs n)).steps, fun n => (advance (configs n)).nonempty⟩
  exact ⟨run, fun n => (advance (configs n)).fair, fun n => (configs n).val.1, rfl,
    fun n => (configs n).property.2, fun n => (advance (configs n)).matched⟩

theorem match_fair_divergence (sim : PoolSimulation targetStep sourceStep observe)
    {target source : Pool Expr Value State} (related : sim.related target source)
    (safe : PoolSafe sourceStep source)
    (diverges : FairDiverges targetStep target) : FairDiverges sourceStep source := by
  obtain ⟨run, fair⟩ := diverges
  obtain ⟨sourceRun, sourceFair, _⟩ := matchFairRounds sim (.inr trivial) related safe run fair
  exact ⟨sourceRun, sourceFair⟩

theorem match_aligned_fair (sim : PoolSimulation targetStep sourceStep observe)
    (sync : sim.SynchronousReturns) {target source : Pool Expr Value State}
    (related : sim.related target source) (safe : PoolSafe sourceStep source)
    (targetRun : ScheduledRun targetStep target) (fair : targetRun.Fair) :
    ∃ sourceRun : ScheduledRun sourceStep source, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, sim.related (targetRun.pool (index n)) (sourceRun.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule targetRun.schedule (index n) count) (sourceRun.schedule n) := by
  obtain ⟨sourceRun, sourceFair, index, start, paired, rounds⟩ :=
    matchFairRounds sim (mayFinish := False) (.inl sync) related safe targetRun fair
  refine ⟨sourceRun, sourceFair, index, start, paired, ?_⟩
  intro n
  obtain ⟨count, indexEq, aligned⟩ := (rounds n).align
  refine ⟨count, ?_, indexEq, aligned⟩
  intro zero
  subst count
  have empty : sourceRun.schedule n = [] := by
    generalize sourceRun.schedule n = js at aligned ⊢
    cases aligned
    rfl
  exact sourceRun.nonempty n empty

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter
