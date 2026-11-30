module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Append

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed Programs)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
open OpenCall (Program seq overwrite)
open PhaseScheduler.Peer (StablePermit)

theorem bind_primitive (program : Program) (s : Sparse.State) (v : Sparse.Scalar) (e : Source.Expr) :
    Source.PrimStep (Allocation.Head program) (seq (.val [v]) e) s e s [] :=
  ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind rfl))⟩

private theorem copy_primitive {program : Program} {s : Sparse.State} {p : Sparse.Place}
    {v : Sparse.Scalar} (frames : List Source.Frame) (permit : StablePermit p s)
    (heap : s.heap p.location = some v) :
    Source.PrimStep (Allocation.Head program) (Source.fill frames (.copy (.place p))) s
      (Source.fill frames (.val [v])) s [] := by
  obtain ⟨_, lookup, fixed⟩ := permit.fixedTree
  have read := Callee.Read.blocks_read_of_fixed_write permit.size lookup fixed
  have bytes : Source.readMem s.heap p.location.1 p.location.2 p.size = some [v] := by
    simp [permit.size, Source.readMem, heap]
  exact ⟨frames, _, _, rfl, rfl, .entry (.copyBind (.copyPositive (by simp [permit.size]) bytes read))⟩

private theorem read_primitive {program : Program} {s : Sparse.State} {p : Sparse.Place}
    {v : Sparse.Scalar} (rest : Source.Expr) (permit : StablePermit p s)
    (heap : s.heap p.location = some v) :
    Source.PrimStep (Allocation.Head program) (seq (.copy (.place p)) rest) s (seq (.val [v]) rest) s [] :=
  copy_primitive [.letRhs none rest] permit heap

private theorem read_to_primitive {program : Program} {s : Sparse.State} {src dst : Sparse.Place}
    {v : Sparse.Scalar} (rest : Source.Expr) (permit : StablePermit src s)
    (heap : s.heap src.location = some v) :
    Source.PrimStep (Allocation.Head program) (seq (bindStore dst (.copy (.place src))) rest) s
      (seq (bindStore dst (.val [v])) rest) s [] :=
  copy_primitive [.letRhs (some "loaded") (.write (.place dst) (.var "loaded")), .letRhs none rest] permit heap

private theorem bind_store_primitive {program : Program} {s : Sparse.State}
    (dst : Sparse.Place) (v : Sparse.Scalar) (rest : Source.Expr) :
    Source.PrimStep (Allocation.Head program) (seq (bindStore dst (.val [v])) rest) s
      (seq (Callee.store dst v) rest) s [] := by
  refine ⟨[.letRhs none rest], _, _, rfl, ?_, .entry (.copyBind (.bind (r := .val [v]) rfl))⟩
  simp [Source.fill, Source.Frame.fill, Expr.bindResult, Expr.subst, Result.toExpr, seq, Callee.store]

private theorem write_primitive {program : Program} {s : Sparse.State} {p : Sparse.Place}
    (rest : Source.Expr) (v : Sparse.Scalar) (permit : StablePermit p s) :
    Source.PrimStep (Allocation.Head program) (seq (Callee.store p v) rest) s
      (Plan.discard rest) (overwrite s p.location v) [] := by
  obtain ⟨_, heap⟩ := permit.allocated
  obtain ⟨_, lookup, fixed⟩ := permit.fixedTree
  exact ⟨[.letRhs none rest], _, _, rfl, rfl, .entry (.openCall (OpenCall.fixed_write permit.size heap lookup fixed))⟩

theorem scheduled_primitive {program : Program} {s u : Sparse.State} {e out : Source.Expr}
    (step : Source.PrimStep (Allocation.Head program) e s out u []) :
    Scheduled.Step program s e (asThread out) u := by
  obtain ⟨k, f, g, input, output, rule⟩ := step
  exact ⟨_, ⟨k, f, g, input, output, Or.inl rule⟩, rfl⟩

theorem selected_primitive {program : Program} {p : Pool} {i : Nat} {e out : Source.Expr} {u : Sparse.State}
    (found : p.threads[i]? = some (.inl e))
    (step : Source.PrimStep (Allocation.Head program) e p.state out u []) :
    Step program p i [] (p.replace i (asThread out) u) :=
  empty_step_iff.mpr (.run found (scheduled_primitive step))

theorem selected_inv {program : Program} {p q : Pool} {i : Nat} {e out : Source.Expr} {u : Sparse.State}
    {spawned : List Source.Expr} (found : p.threads[i]? = some (.inl e))
    (known : Source.PrimStep (Allocation.Head program) e p.state out u [])
    (actual : Step program p i spawned q) : spawned = [] ∧ q = p.replace i (asThread out) u := by
  have empty := Finite.empty_of_ready found ⟨_, _, scheduled_primitive known⟩ actual
  subst spawned
  cases empty_step_iff.mp actual with
  | run selected one =>
    cases Sum.inl.inj (Option.some.inj (found.symm.trans selected))
    obtain ⟨_, edge, rfl⟩ := one
    cases Scheduled.primitive_unique known edge
    exact ⟨rfl, rfl⟩

theorem prefix_read_selected {program : Program} {p : Pool} {i : Nat} {place : Sparse.Place}
    {rest : Source.Expr} {v : Sparse.Scalar} (found : p.threads[i]? = some (.inl (seq (.copy (.place place)) rest)))
    (permit : StablePermit place p.state) (heap : p.state.heap place.location = some v) :
    Step program p i [] (p.replace i (.inl (seq (.val [v]) rest)) p.state) :=
  selected_primitive found (read_primitive rest permit heap)

theorem read_to_selected {program : Program} {p : Pool} {i : Nat} {src dst : Sparse.Place}
    {rest : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (seq (bindStore dst (.copy (.place src))) rest)))
    (permit : StablePermit src p.state) (heap : p.state.heap src.location = some v) :
    Step program p i [] (p.replace i (.inl (seq (bindStore dst (.val [v])) rest)) p.state) :=
  selected_primitive found (read_to_primitive rest permit heap)

theorem bind_store_selected {program : Program} {p : Pool} {i : Nat} {dst : Sparse.Place}
    {rest : Source.Expr} {v : Sparse.Scalar}
    (found : p.threads[i]? = some (.inl (seq (bindStore dst (.val [v])) rest))) :
    Step program p i [] (p.replace i (.inl (seq (Callee.store dst v) rest)) p.state) :=
  selected_primitive found (bind_store_primitive dst v rest)

theorem prefix_write_selected {program : Program} {p : Pool} {i : Nat} {place : Sparse.Place}
    {rest : Source.Expr} {v : Sparse.Scalar} (found : p.threads[i]? = some (.inl (seq (Callee.store place v) rest)))
    (permit : StablePermit place p.state) :
    Step program p i [] (p.replace i (.inl (Plan.discard rest)) (overwrite p.state place.location v)) :=
  selected_primitive found (write_primitive rest v permit)

theorem prefix_running {r : OpenCall.ScalarRel} {plan : Plan} {eT eS : Source.Expr}
    (code : PrefixCode r plan.footprint plan.forkTarget plan.forkSource eT eS) :
    asThread eT = .inl eT ∧ asThread eS = .inl eS := by
  cases code <;> exact ⟨rfl, rfl⟩

theorem pending_edges {m : PhaseScheduler.Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {j : Nat} {plan : Plan} {eT eS : Source.Expr}
    (rel : Related m site fs plans t s) (cert : FramedPending m.scalarRel fs j plan t s)
    (code : PrefixCode m.scalarRel plan.footprint plan.forkTarget plan.forkSource eT eS) :
    (eT = plan.forkTarget ∧ eS = plan.forkSource) ∨
    ∃ nextT nextS stateT stateS,
      Source.PrimStep (Allocation.Head (installed m site).targetProgram) eT t.state nextT stateT [] ∧
      Source.PrimStep (Allocation.Head (installed m site).sourceProgram) eS s.state nextS stateS [] ∧
      PrefixCode m.scalarRel plan.footprint plan.forkTarget plan.forkSource nextT nextS ∧
      PeerEffect m.scalarRel plan.footprint t.state s.state stateT stateS := by
  obtain ⟨_, _, _, _, frames, _⟩ := rel.framed
  obtain ⟨_, _, _, _, _, pt, ps⟩ := frames.atPeer cert.footprint
  cases code with
  | ready => exact .inl ⟨rfl, rfl⟩
  | read member tail =>
    have permitT := pt _ member
    have permitS := ps _ member
    obtain ⟨_, heapT⟩ := permitT.allocated
    obtain ⟨_, heapS⟩ := permitS.allocated
    exact .inr ⟨_, _, _, _, read_primitive _ permitT heapT, read_primitive _ permitS heapS, .bind tail, .idle⟩
  | write member values tail =>
    exact .inr ⟨_, _, _, _, write_primitive _ _ (pt _ member), write_primitive _ _ (ps _ member),
      .bind tail, .store member values⟩
  | bind tail => exact .inr ⟨_, _, _, _, bind_primitive .., bind_primitive .., tail, .idle⟩
  | readTo member destination tail =>
    have permitT := pt _ member
    have permitS := ps _ member
    obtain ⟨v, heapT⟩ := permitT.allocated
    obtain ⟨_, heapS, values⟩ := cert.publicByte _ member v heapT
    exact .inr ⟨_, _, _, _, read_to_primitive _ permitT heapT, read_to_primitive _ permitS heapS,
      .loaded destination values tail, .idle⟩
  | loaded destination values tail =>
    exact .inr ⟨_, _, _, _, bind_store_primitive .., bind_store_primitive .., .write destination values tail, .idle⟩

theorem pending_progress {m : PhaseScheduler.Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {j : Nat} {plan : Plan} (rel : Related m site fs plans t s)
    (atPlan : plans[j]? = some (some plan)) : ∃ spawned t', Step (installed m site).targetProgram t (j + 1) spawned t' := by
  obtain ⟨eT, eS, foundT, _, code⟩ := (rel.atPending atPlan).code
  rcases pending_edges rel (rel.atPending atPlan) code with ⟨rfl, rfl⟩ | ⟨_, _, _, _, target, _⟩
  · exact ⟨_, _, fork_selected foundT⟩
  · exact ⟨[], _, selected_primitive foundT target⟩

private theorem byte_effect {r : OpenCall.ScalarRel} {fp : Footprint} {t s t' s' : Sparse.State}
    {loc : Location} (effect : PeerEffect r fp t s t' s')
    (before : PublicAt r t.heap s.heap loc) : PublicAt r t'.heap s'.heap loc := by
  cases effect with
  | idle => exact before
  | @store v w p _ values =>
    by_cases eq : loc = p.location
    · intro value found
      simp [overwrite, eq] at found
      exact ⟨w, by simp [overwrite, eq], found ▸ values⟩
    · simpa [PublicAt, overwrite, eq] using before

theorem match_prefix {m : PhaseScheduler.Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {j : Nat} {plan : Plan} (programs : Programs m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (atPlan : plans[j]? = some (some plan))
    (actual : Step (installed m site).targetProgram t (j + 1) [] t') :
    t'.threads.length = t.threads.length ∧
      ∃ s', Step (installed m site).sourceProgram s (j + 1) [] s' ∧ Related m site fs plans t' s' ∧
        KeepsOthers fs (j + 1) t s t' s' ∧ PeerEffect m.scalarRel plan.footprint t.state s.state t'.state s'.state := by
  have cert := rel.atPending atPlan
  obtain ⟨eT, eS, foundT, foundS, code⟩ := cert.code
  rcases pending_edges rel cert code with ⟨rfl, rfl⟩ |
    ⟨nextT, nextS, stateT, stateS, edgeT, edgeS, next, effect⟩
  · cases (fork_selected_inv foundT actual).1
  · have apart : j + 1 ≠ site.peer + 1 := by
      intro eq
      rw [Nat.succ.inj eq, rel.loopOrdinary] at atPlan
      cases atPlan
    obtain ⟨_, rfl⟩ := selected_inv foundT edgeT actual
    have stepS := selected_primitive foundS edgeS
    let afterS := s.replace (j + 1) (asThread nextS) stateS
    have boundT := (List.getElem?_eq_some_iff.mp foundT).1
    have boundS := (List.getElem?_eq_some_iff.mp foundS).1
    obtain ⟨framed, kept⟩ := Aliases.frame_effect programs.caller policy rel.framed cert.footprint .done effect
    rw [← view_replace_pending site plans t atPlan apart boundT (asThread nextT) stateT,
      ← view_replace_pending site plans s atPlan apart boundS (asThread nextS) stateS] at framed
    have lookup {k : Nat} (other : k ≠ j + 1) :
        (t.replace (j + 1) (asThread nextT) stateT).threads[k]? = t.threads[k]? ∧
          afterS.threads[k]? = s.threads[k]? :=
      ⟨List.getElem?_set_ne other.symm, List.getElem?_set_ne other.symm⟩
    have cycle := lookup apart.symm
    refine ⟨List.length_set, afterS, stepS,
      ⟨rel.length, framed, rel.loopPlace, rel.loopOrdinary, ?_, ?_⟩, ⟨fun _ => lookup, kept.2⟩, effect⟩
    · rw [cycle.1, cycle.2]
      exact rel.loop
    · intro k other found
      have old := rel.atPending found
      refine ⟨⟨old.certified, old.footprint, ?_⟩, fun p member => byte_effect effect (old.publicByte p member)⟩
      by_cases same : k = j
      · subst k
        cases Option.some.inj (Option.some.inj (found.symm.trans atPlan))
        obtain ⟨runT, runS⟩ := prefix_running next
        refine ⟨nextT, nextS, ?_, ?_, next⟩
        · exact (List.getElem?_set_self boundT).trans (congrArg some runT)
        · exact (List.getElem?_set_self boundS).trans (congrArg some runS)
      · have keeps := lookup (k := k + 1) (by omega)
        rw [keeps.1, keeps.2]
        exact old.code

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
