module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18

private theorem prim_mono {head wider : Source.HeadRelation}
    (incl : ∀ {e s e' s' spawned}, head e s e' s' spawned → wider e s e' s' spawned)
    {e s e' s' spawned} (step : Source.PrimStep head e s e' s' spawned) :
    Source.PrimStep wider e s e' s' spawned := by
  obtain ⟨frames, redex, reduct, input, output, head⟩ := step
  exact ⟨frames, redex, reduct, input, output, incl head⟩

private theorem prefix_envelope {e s e' s' spawned} (step : PrefixHead e s e' s' spawned) :
    Source.HeadEnvelope e s e' s' spawned := by
  cases step with
  | letPS result => exact Or.inl (.bind result)
  | headImpure expr _ =>
    cases expr with
    | writeBS => exact Or.inr (.write _ _)
    | deallocBS => exact Or.inr (.free _)

private theorem exit_envelope {e s e' s' spawned} (step : BaseStep e s e' s' spawned) :
    Source.HeadEnvelope e s e' s' spawned := by
  cases step with
  | letPS result => exact Or.inl (.bind result)
  | headImpure expr _ =>
    cases expr
    exact Or.inr (.endCall _)

-- Add the checked Copy/Let rules solely to use the shared context inversion.
private def withCopy (head : Source.HeadRelation) : Source.HeadRelation :=
  fun e s e' s' spawned => head e s e' s' spawned ∨ Source.CopyBindHead e s e' s' spawned

private theorem withCopy_bounds {head : Source.HeadRelation}
    (shape : ∀ {e s e' s' spawned}, head e s e' s' spawned → Source.HeadEnvelope e s e' s' spawned) :
    Source.HeadBounds (withCopy head) :=
  ⟨Or.inr, fun h => h.elim shape Or.inl⟩

private theorem suffix_envelope {e s e' s' spawned} (step : SuffixHead e s e' s' spawned) :
    Source.HeadEnvelope e s e' s' spawned :=
  step.elim prefix_envelope exit_envelope

private theorem head_of_literal_operand {head : Source.HeadRelation} (bounds : Source.HeadBounds head)
    {e e' s s' spawned}
    (operand : ∀ frame hole, e = Source.Frame.fill frame hole → hole.toResult ≠ none)
    (step : Source.PrimStep head e s e' s' spawned) : head e s e' s' spawned := by
  obtain ⟨frames, redex, reduct, input, output, base⟩ := step
  rcases List.eq_nil_or_concat frames with rfl | ⟨inner, frame, rfl⟩
  · cases input
    cases output
    exact base
  · rw [List.concat_eq_append, show Source.fill (inner ++ [frame]) redex =
        frame.fill (Source.fill inner redex) from List.foldl_append] at input
    have innerStep : Source.PrimStep head (Source.fill inner redex) s
        (Source.fill inner reduct) s' spawned := ⟨inner, _, _, rfl, rfl, base⟩
    exact (operand frame _ input (Source.prim_step_result_stuck bounds innerStep)).elim

theorem step_to_suffix {s s' : Sparse.State} {e : Source.Expr} {next : Thread}
    (step : Step s e next s') : SuffixStep s e next s' := by
  obtain ⟨e', prim, rfl⟩ := step
  exact ⟨e', prim_mono Or.inr prim, rfl⟩

private theorem no_prefix_exit {s s' : Sparse.State} {call : CallId} {e' : Source.Expr}
    (step : Source.PrimStep PrefixHead (exit call) s e' s' []) : False := by
  let bounds := withCopy_bounds prefix_envelope
  have step' : Source.PrimStep (withCopy PrefixHead) (exit call) s e' s' [] := prim_mono Or.inl step
  obtain ⟨rhs', _, rhsStep, _⟩ :=
    ((Source.prim_step_let_iff bounds none (.endCall (.val [.callId call])) (.val []) e' s s' []).mp
      step').resolve_left (by rintro ⟨_, impossible, _⟩; cases impossible)
  have head := head_of_literal_operand bounds (e := .endCall (.val [.callId call])) (by
    intro frame hole eq
    cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.endCall.injEq] at eq
    subst hole
    exact nofun) rhsStep
  rcases head with pref | copy
  · cases pref with
    | headImpure expr _ => cases expr
  · cases copy

theorem suffix_step_exit_iff {s s' : Sparse.State} {call : CallId} {next : Thread} :
    SuffixStep s (exit call) next s' ↔ Step s (exit call) next s' := by
  refine ⟨?_, step_to_suffix⟩
  rintro ⟨e', ⟨frames, redex, reduct, input, output, head⟩, eq⟩
  rcases head with pref | base
  · exact (no_prefix_exit ⟨frames, redex, reduct, input, output, pref⟩).elim
  · exact ⟨e', ⟨frames, redex, reduct, input, output, base⟩, eq⟩

private def afterFree (call : CallId) : Source.Expr :=
  .letE none (.val [.poison]) (exit call)

private theorem suffix_free_inv {s s' : Sparse.State} {loc : Location}
    {tag : Sparse.NumericTag} {call : CallId} {next : Thread}
    (step : SuffixStep s (freeThenExit loc tag call) next s') :
    next = .inl (afterFree call) ∧ s' = freeCell s loc := by
  obtain ⟨e', prim, rfl⟩ := step
  let bounds := withCopy_bounds suffix_envelope
  have enlarged : Source.PrimStep (withCopy SuffixHead) (freeThenExit loc tag call) s e' s' [] :=
    prim_mono Or.inl prim
  let p : Sparse.Place := ⟨loc, tag, 1⟩
  obtain ⟨rhs', _, rhsStep, rfl⟩ :=
    ((Source.prim_step_let_iff bounds none (.free (.place p)) (exit call) e' s s' []).mp
      enlarged).resolve_left (by rintro ⟨_, impossible, _⟩; cases impossible)
  have head := head_of_literal_operand bounds (e := .free (.place p)) (by
    intro frame hole eq
    cases frame <;> simp only [Source.Frame.fill, reduceCtorEq, Expr.free.injEq] at eq
    subst hole
    exact nofun) rhsStep
  dsimp only [p] at head
  rcases head with (pref | base) | copy
  · cases pref with
    | headImpure expr bor =>
      cases expr
      cases bor
      exact ⟨rfl, rfl⟩
  · cases base with
    | headImpure expr _ => cases expr
  · cases copy

private theorem suffix_poison_let_inv {s s' : Sparse.State} {body : Source.Expr} {next : Thread}
    (step : SuffixStep s (.letE none (.val [.poison]) body) next s') :
    next = asThread body ∧ s' = s := by
  obtain ⟨e', prim, rfl⟩ := step
  let bounds := withCopy_bounds suffix_envelope
  have enlarged : Source.PrimStep (withCopy SuffixHead) (.letE none (.val [.poison]) body) s e' s' [] :=
    prim_mono Or.inl prim
  obtain ⟨result, eq, rfl, rfl, _⟩ :=
    ((Source.prim_step_let_iff bounds none (.val [.poison]) body e' s s' []).mp enlarged).resolve_right
      (by rintro ⟨_, impossible, _⟩; cases impossible)
  exact ⟨rfl, rfl⟩

theorem prefix_steps_to_suffix {n : Nat} {e last : Source.Expr} {s s' : Sparse.State}
    (run : Source.Steps PrefixHead n e s last s') :
    Concurrent.LocalSteps SuffixStep n (asThread e) s (asThread last) s' := by
  induction n generalizing e s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := run
    exact .refl
  | succ n ih =>
    obtain ⟨e', next, prim, rest⟩ := run
    have step := prim_mono (head := PrefixHead) (wider := SuffixHead) Or.inl prim
    have running : e.toResult = none :=
      Source.prim_step_result_stuck .envelope (prim_mono suffix_envelope step)
    rw [asThread, running]
    exact .cons ⟨e', step, rfl⟩ (ih rest)

private theorem lift_exit_run {n : Nat} {first last : Thread} {s s' : Sparse.State}
    (run : Concurrent.LocalSteps Step n first s last s') :
    Concurrent.LocalSteps SuffixStep n first s last s' := by
  induction run with
  | refl => exact .refl
  | cons step _ ih => exact .cons (step_to_suffix step) ih

private theorem local_append {n m : Nat} {first mid last : Thread} {s s' s'' : Sparse.State}
    (prefixRun : Concurrent.LocalSteps SuffixStep n first s mid s')
    (suffixRun : Concurrent.LocalSteps SuffixStep m mid s' last s'') :
    Concurrent.LocalSteps SuffixStep (m + n) first s last s'' := by
  induction prefixRun with
  | refl => exact suffixRun
  | cons step _ ih => exact .cons step (ih suffixRun)

theorem post_g_suffix {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {target source : Sparse.State}
    {call : CallId} {tag : Tag} {loc localLoc : Location} {via localTag : Sparse.NumericTag}
    (related : StateRel scalarRel view owners target source) (wf : Source.StateWF source)
    (retag : ActivatedRetag source call tag loc) (owned : ProtectedScalar view owners source call tag loc)
    (numeric : tag.getLast? = some via) (cleanup : LocalCleanup target source loc localLoc localTag)
    (targetZero : target.heap loc = some (.integer 0)) (zeroRel : scalarRel (.integer 0) (.integer 0)) :
    SuffixRefines
      (fun t s => StateRel scalarRel ((view.free localLoc).publish tag) ((owners.emptyPayload call).erase call)
        t s ∧ PublicAt scalarRel t.heap s.heap loc)
      [3, 1, 1, 1] (.inl (freeThenExit localLoc localTag call)) target
      (.inl (writeThenFree loc via localLoc localTag call)) source := by
  obtain ⟨sp, tp, sourcePrefix, targetPrefix, postRel, published, postWF, postRetag⟩ :=
    store_free_publish related wf retag owned numeric cleanup targetZero zeroRel
  have sourceRun := prefix_steps_to_suffix sourcePrefix
  have targetRun := prefix_steps_to_suffix targetPrefix
  cases targetRun with
  | cons free freeTail =>
    obtain ⟨rfl, rfl⟩ := suffix_free_inv free
    cases freeTail with
    | cons bind tail =>
      cases tail
      have targetState := (suffix_poison_let_inv bind).2
      subst tp
      have ⟨exitProgress, exitMatch⟩ := match_published_exit postRel published postWF postRetag
      refine ⟨⟨_, _, free⟩, ?_⟩
      intro next target' free'
      obtain ⟨rfl, rfl⟩ := suffix_free_inv free'
      cases sourceRun with
      | cons write s1 =>
        cases s1 with
        | cons writeLet s2 =>
          cases s2 with
          | cons sourceFree s3 =>
            refine ⟨_, _, .cons write (.cons writeLet (.cons sourceFree .refl)), ⟨_, _, bind⟩, ?_⟩
            intro next target' bind'
            obtain ⟨rfl, rfl⟩ := suffix_poison_let_inv bind'
            refine ⟨_, _, s3, ?_, ?_⟩
            · obtain ⟨_, step⟩ := exitProgress
              exact ⟨_, _, step_to_suffix step⟩
            · intro next target' step
              obtain ⟨rfl, source', sourceExit, rel, pub⟩ := exitMatch (suffix_step_exit_iff.mp step)
              refine ⟨_, source', lift_exit_run sourceExit, ⟨_, _, step_to_suffix (after_exit_step _)⟩, ?_⟩
              intro next target'' finish
              obtain ⟨rfl, rfl⟩ := suffix_poison_let_inv finish
              exact ⟨_, source', .cons (step_to_suffix (after_exit_step _)) .refl, rfl, rfl, rel, pub⟩

private theorem target_run {final : Sparse.State → Sparse.State → Prop} {counts : List Nat}
    {t s : Thread} {target source : Sparse.State}
    (sim : SuffixRefines final counts t target s source) :
    ∃ next state, Concurrent.LocalSteps SuffixStep counts.length t target next state := by
  induction counts generalizing t s target source with
  | nil => exact ⟨t, target, .refl⟩
  | cons count counts ih =>
    cases t with
    | inr _ => exact sim.elim
    | inl e =>
      obtain ⟨⟨next, state, step⟩, matchStep⟩ := sim
      obtain ⟨peer, source', _, rest⟩ := matchStep step
      obtain ⟨last, state', run⟩ := ih rest
      exact ⟨last, state', .cons step run⟩

private theorem match_run {final : Sparse.State → Sparse.State → Prop} {counts : List Nat}
    {t s next : Thread} {target source target' : Sparse.State}
    (sim : SuffixRefines final counts t target s source)
    (run : Concurrent.LocalSteps SuffixStep counts.length t target next target') :
    next = .inr (.val []) ∧ ∃ source',
      Concurrent.LocalSteps SuffixStep counts.sum s source (.inr (.val [])) source' ∧
      final target' source' := by
  induction counts generalizing t s next target source target' with
  | nil =>
    cases run
    obtain ⟨rfl, rfl, finish⟩ := sim
    exact ⟨rfl, _, .refl, finish⟩
  | cons count counts ih =>
    cases run with
    | cons step tail =>
      obtain ⟨_, matchStep⟩ := sim
      obtain ⟨peer, state, prefixRun, rest⟩ := matchStep step
      obtain ⟨eq, source', suffixRun, finish⟩ := ih rest tail
      refine ⟨eq, source', ?_, finish⟩
      simpa only [List.sum_cons, Nat.add_comm count counts.sum] using local_append prefixRun suffixRun

private theorem selected_run_inv {pool last : Pool} {n i : Nat} {first : Thread}
    (lookup : pool.threads[i]? = some first)
    (run : Concurrent.PoolSteps SuffixStep pool (List.replicate n i) last) :
    ∃ next state, Concurrent.LocalSteps SuffixStep n first pool.state next state ∧
      last = pool.replace i next state := by
  induction n generalizing pool last first with
  | zero =>
    cases run
    obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp lookup
    have unchanged := List.set_getElem_self bound
    rw [value] at unchanged
    exact ⟨first, pool.state, .refl, by cases pool; simp_all [Concurrent.Pool.replace]⟩
  | succ n ih =>
    cases run with
    | cons firstStep tail =>
      cases firstStep with
      | run atSlot step =>
        rename_i _ successor nextState
        have eq := Option.some.inj (lookup.symm.trans atSlot)
        subst first
        obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atSlot
        have atNext : (pool.replace i successor nextState).threads[i]? = some successor :=
          List.getElem?_set_self bound
        obtain ⟨next, state, localRun, endpoint⟩ := ih atNext tail
        exact ⟨next, state, .cons step localRun,
          by simpa [Concurrent.Pool.replace, List.set_set] using endpoint⟩

theorem post_g_suffix_in_pool {scalarRel : Sparse.Scalar → Sparse.Scalar → Prop}
    {view : HeapletView} {owners : CallMap} {threadRel : Nat → Thread → Thread → Prop}
    {target source : Pool} {i : Nat} {call : CallId} {tag : Tag} {loc localLoc : Location}
    {via localTag : Sparse.NumericTag}
    (related : PoolRel scalarRel view owners threadRel target source) (wf : Source.StateWF source.state)
    (retag : ActivatedRetag source.state call tag loc)
    (owned : ProtectedScalar view owners source.state call tag loc)
    (numeric : tag.getLast? = some via)
    (cleanup : LocalCleanup target.state source.state loc localLoc localTag)
    (targetZero : target.state.heap loc = some (.integer 0)) (zeroRel : scalarRel (.integer 0) (.integer 0))
    (targetAt : target.threads[i]? = some (.inl (freeThenExit localLoc localTag call)))
    (sourceAt : source.threads[i]? = some (.inl (writeThenFree loc via localLoc localTag call)))
    (returned : threadRel i (.inr (.val [])) (.inr (.val []))) :
    (∃ target', Concurrent.PoolSteps SuffixStep target (List.replicate 4 i) target') ∧
    ∀ {target'}, Concurrent.PoolSteps SuffixStep target (List.replicate 4 i) target' →
      ∃ source', Concurrent.PoolSteps SuffixStep source (List.replicate 6 i) source' ∧
        target'.threads[i]? = some (.inr (.val [])) ∧ source'.threads[i]? = some (.inr (.val [])) ∧
        PoolRel scalarRel ((view.free localLoc).publish tag) ((owners.emptyPayload call).erase call)
          threadRel target' source' ∧ PublicAt scalarRel target'.state.heap source'.state.heap loc := by
  have sim := post_g_suffix related.state wf retag owned numeric cleanup targetZero zeroRel
  obtain ⟨_, _, run⟩ := target_run sim
  refine ⟨⟨_, run.toPool targetAt⟩, ?_⟩
  intro target' actual
  obtain ⟨next, state, actualLocal, rfl⟩ := selected_run_inv targetAt actual
  obtain ⟨rfl, state', matched, finished, publicByte⟩ := match_run sim actualLocal
  obtain ⟨ht, _⟩ := List.getElem?_eq_some_iff.mp targetAt
  obtain ⟨hs, _⟩ := List.getElem?_eq_some_iff.mp sourceAt
  refine ⟨_, matched.toPool sourceAt, List.getElem?_set_self ht, List.getElem?_set_self hs,
    ⟨finished, by simpa [Concurrent.Pool.replace] using related.length, ?_⟩, publicByte⟩
  intro j t s atTarget atSource
  by_cases same : j = i
  · subst j
    simp only [Concurrent.Pool.replace, List.getElem?_set_self ht, Option.some.injEq] at atTarget
    simp only [Concurrent.Pool.replace, List.getElem?_set_self hs, Option.some.injEq] at atSource
    subst t s
    exact returned
  · simp only [Concurrent.Pool.replace, List.getElem?_set_ne (Ne.symm same)] at atTarget atSource
    exact related.threads j t s atTarget atSource

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix
