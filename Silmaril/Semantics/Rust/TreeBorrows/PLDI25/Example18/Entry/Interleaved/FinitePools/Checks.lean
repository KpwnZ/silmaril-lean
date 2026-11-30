module

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Init.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Access

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools

open Concurrent (PoolSteps PoolSafe)
open PhaseScheduler.Peer (StablePermit)
open PhaseScheduler.Peer.Adapter (MatchesSchedule)
open OpenCall (seq overwrite)

private def occupied (b : Block) : Prop := 0 < b ∧ b ≤ 4

private theorem occupied_cases {b : Nat} (within : occupied b) : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by
  have lo : 0 < b := within.1
  have hi : b ≤ 4 := within.2
  omega

private instance (b : Block) : Decidable (occupied b) := by
  unfold occupied
  infer_instance

private def initial : Sparse.State :=
  ⟨fun l => if occupied l.1 ∧ l.2 = 0 then some (.integer l.1) else none,
    fun b => if occupied b then some [Allocation.root b] else none, [], 5, 1⟩

private theorem heap_support {l : Location} (present : initial.heap l ≠ none) :
    occupied l.1 ∧ l.2 = 0 := by
  by_cases within : occupied l.1 ∧ l.2 = 0
  · exact within
  · exact (present (by simp [initial, within])).elim

private theorem tree_at {b : Block} {tree : Sparse.Tree} (found : initial.blocks b = some tree) :
    occupied b ∧ tree = [Allocation.root b] := by
  by_cases inside : occupied b
  · exact ⟨inside, Option.some.inj (by simpa [initial, inside] using found.symm)⟩
  · simp [initial, inside] at found

private theorem layout_at {b : Block} {infos : List Sparse.ItemInfo}
    (found : initial.blocks.layout b = some infos) :
    occupied b ∧ infos = [(Allocation.root b).info] := by
  by_cases inside : occupied b
  · exact ⟨inside, Option.some.inj (by simpa [Sparse.Blocks.layout, initial, inside] using found.symm)⟩
  · simp [Sparse.Blocks.layout, initial, inside] at found

private theorem metadata : Sparse.MetadataValid initial.blocks.layout initial.heap initial.calls
    initial.nextTag initial.nextCall := by
  constructor
  · refine ⟨[1, 2, 3, 4], fun b present => ?_⟩
    cases atLayout : initial.blocks.layout b with
    | none => exact (present atLayout).elim
    | some _ =>
      rcases occupied_cases (layout_at atLayout).1 with rfl | rfl | rfl | rfl <;> simp
  · refine ⟨[(1, 0), (2, 0), (3, 0), (4, 0)], fun ⟨b, o⟩ present => ?_⟩
    obtain ⟨bounds, rfl⟩ := heap_support present
    rcases occupied_cases bounds with rfl | rfl | rfl | rfl <;> simp
  · exact List.nodup_nil
  · simp [initial]
  · intro b infos found
    obtain ⟨inside, rfl⟩ := layout_at found
    refine ⟨inside.1, by simp, ⟨(Allocation.root b).info, by simp, rfl, rfl, rfl, ?_⟩, ?_⟩
    · intro item member
      exact .inl (List.mem_singleton.mp member)
    · intro item member
      obtain rfl := List.mem_singleton.mp member
      refine ⟨by change b < 5; exact Nat.lt_succ_of_le inside.2, ?_, ?_⟩
      · intro _ impossible
        cases impossible
      · intro parents parent rest ancestry
        cases parents <;> cases ancestry
  · intro b c xs ys i j foundB foundC hi hj eq
    obtain ⟨_, rfl⟩ := layout_at foundB
    obtain ⟨_, rfl⟩ := layout_at foundC
    obtain rfl := List.mem_singleton.mp hi
    obtain rfl := List.mem_singleton.mp hj
    exact eq
  · intro b
    constructor
    · intro present
      cases found : initial.blocks.layout b with
      | none => simp [found] at present
      | some _ => exact ⟨0, by simp [initial, (layout_at found).1]⟩
    · rintro ⟨off, present⟩
      have bounds := (heap_support present).1
      simp [Sparse.Blocks.layout, initial, bounds]

private theorem root_valid (b : Block) : (Allocation.root b).Valid := by
  refine ⟨⟨[0], ?_⟩, by simp [Allocation.root], ?_, ?_, ?_⟩
  · intro off present
    simpa [Allocation.root] using present
  · intro _ impossible
    cases impossible
  · intro off perm found
    by_cases zero : off = 0
    · simp [Allocation.root, zero] at found
      cases found
      exact fun _ => rfl
    · simp [Allocation.root, zero] at found
  · intro _ _ _ impossible
    exact (impossible rfl).elim

private theorem wf : Source.StateWF initial := by
  refine ⟨⟨metadata, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro b tree found item member
    obtain ⟨_, rfl⟩ := tree_at found
    obtain rfl := List.mem_singleton.mp member
    exact root_valid b
  · intro b tree found item member _ off
    obtain ⟨inside, rfl⟩ := tree_at found
    obtain rfl := List.mem_singleton.mp member
    by_cases zero : off = 0 <;> simp [Allocation.root, initial, zero, inside]
  · intro b tree found parent hp child hc _ off init
    obtain ⟨_, rfl⟩ := tree_at found
    simpa only [List.mem_singleton.mp hp, List.mem_singleton.mp hc] using init
  · intro b tree found parent hp child hc _ off active
    obtain ⟨_, rfl⟩ := tree_at found
    simpa only [List.mem_singleton.mp hp, List.mem_singleton.mp hc] using active
  · intro b tree found _ _ child hc _ _ _ impossible
    obtain ⟨_, rfl⟩ := tree_at found
    rw [List.mem_singleton.mp hc] at impossible
    cases impossible
  · intro b tree found first hf second hs cousin
    obtain ⟨_, rfl⟩ := tree_at found
    rw [List.mem_singleton.mp hf, List.mem_singleton.mp hs] at cousin
    simp [accessRelation] at cousin

private def p : Sparse.Place := ⟨(2, 0), 2, 1⟩
private def q : Sparse.Place := ⟨(3, 0), 3, 1⟩
private def additional : Sparse.Place := ⟨(4, 0), 4, 1⟩

private def footprints : List Footprint := [[p, additional], [q]]

private def program : OpenCall.Program := fun _ => some ⟨"arg", .val []⟩

private def view : HeapletView := ⟨fun _ => False, fun _ _ => False⟩

private def owners : CallMap := fun _ => none

private theorem byte (loc : Location) : PublicAt Eq initial.heap initial.heap loc :=
  fun v found => ⟨v, found, rfl⟩

private theorem initial_related : StateRel Eq view owners initial initial := by
  refine ⟨fun _ => rfl, ?_, rfl, rfl, rfl, fun loc _ => .inl (byte loc), ?_, ?_⟩
  · intro b
    cases found : initial.blocks b with
    | none => trivial
    | some tree =>
      obtain ⟨_, rfl⟩ := tree_at found
      intro off
      refine ⟨rfl, ?_⟩
      intro a ha b hb _
      simp only [List.map_singleton, List.mem_singleton] at ha hb
      subst a
      subst b
      exact ⟨rfl, .refl _⟩
  · intro _ _ impossible
    cases impossible
  · intro _ _ _ _ _ _ _ impossible
    cases impossible

private theorem permit {b : Block} (inside : occupied b) :
    StablePermit ⟨(b, 0), b, 1⟩ initial := by
  have found : initial.blocks b = some [Allocation.root b] := by simp [initial, inside]
  refine ⟨⟨rfl, ⟨.integer b, by simp [initial, inside]⟩,
     ⟨[Allocation.root b], found, ?_⟩⟩, ?_⟩
  · simp [ProtectedWrite.write, ProtectedWrite.writeItem, ProtectedWrite.writeAt,
      Sparse.Place.offsets, Sparse.Item.effective, Allocation.root, Sparse.ItemInfo.path,
      accessRelation, protectorActive, applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal] <;>
      (funext off; by_cases zero : off = 0 <;> simp [zero])
  · intro tree lookup item member
    rw [found] at lookup
    cases lookup
    obtain rfl := List.mem_singleton.mp member
    rfl

private def secondStore : Source.Expr :=
  seq (Callee.store additional (.integer 40)) (.val [])

private def firstPeer : Thread := .inl (seq (Callee.store p (.integer 20)) secondStore)
private def secondPeer : Thread := .inl (seq (Callee.store q (.integer 30)) (.val []))

private def initialPool (target : Bool) : Example18.Pool :=
  pool (Scheduled.initial initial (1, 0) 1 (.val []) (.val []) target) [firstPeer, secondPeer]

private theorem first_permits : Permits [p, additional] initial := by
  intro place member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact permit (b := 2) (by decide)
  · exact permit (b := 4) (by decide)

private theorem second_permits : Permits [q] initial := by
  intro place member
  obtain rfl := List.mem_singleton.mp member
  exact permit (b := 3) (by decide)

private theorem frames : Frames Eq footprints (initialPool true) (initialPool false) := by
  refine ⟨rfl, rfl, ?_⟩
  intro j footprint found
  rcases j with _ | j
  · have same : [p, additional] = footprint := Option.some.inj found
    subst footprint
    exact ⟨_, _, rfl, rfl, .write (by simp) rfl (.write (by simp) rfl .done), first_permits, first_permits⟩
  · rcases j with _ | j
    · have same : [q] = footprint := Option.some.inj found
      subst footprint
      exact ⟨_, _, rfl, rfl, .write (by simp) rfl .done, second_permits, second_permits⟩
    · simp [footprints] at found

private theorem blocks_apart {a b : Sparse.Place} (ha : a ∈ [p, additional]) (hb : b ∈ [q]) :
    a.location.1 ≠ b.location.1 := by
  obtain rfl := List.mem_singleton.mp hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> decide

private theorem apart {i j : Nat} {left right : Footprint}
    (atLeft : footprints[i]? = some left) (atRight : footprints[j]? = some right) (different : i ≠ j)
    {a b : Sparse.Place} (ha : a ∈ left) (hb : b ∈ right) : a.location.1 ≠ b.location.1 := by
  have il := (List.getElem?_eq_some_iff.mp atLeft).choose
  have jl := (List.getElem?_eq_some_iff.mp atRight).choose
  have order : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
    simp [footprints] at il jl
    omega
  rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases Option.some.inj atLeft
    cases Option.some.inj atRight
    exact blocks_apart ha hb
  · cases Option.some.inj atLeft
    cases Option.some.inj atRight
    exact (blocks_apart hb ha).symm

private theorem concrete_related :
    ∃ block,
      let m := Scheduled.model program program (fun _ => False) Eq Eq view owners
        initial (1, 0) 1 block (.val []) (.val []) (.val []) (.val [])
      Policy m footprints ∧ PhaseScheduler.RelatedPrograms m ∧ Related m footprints (initialPool true) (initialPool false) := by
  have root : RootReferent initial (1, 0) 1 := ⟨rfl, ⟨_, rfl, rfl⟩⟩
  have table : Callee.ProgramRel program program (fun _ => False) Eq Eq := by
    intro _ fn found
    have same : (⟨"arg", .val []⟩ : OpenCall.Function) = fn := Option.some.inj found
    subst fn
    refine ⟨_, found, ?_⟩
    intro _ _ _
    simpa [OpenCall.Function.apply, Expr.subst, WellFounded.fix_eq, Result.toExpr] using
      (Callee.Body.ret (allowed := fun _ => False) (scalarRel := Eq)
        (resultRel := Eq) (rt := .val []) rfl)
  refine literal_related (programT := program) (programS := program) initial_related wf wf root root
    (byte _) (fun _ _ _ _ impossible => nomatch impossible) table rfl rfl
    (fun _ impossible => impossible.elim) (fun _ impossible => impossible.elim) rfl frames ?_ apart
  intro j footprint found place member
  refine ⟨?_, ?_, fun _ impossible => impossible.elim⟩
  · rcases j with _ | j
    · cases Option.some.inj found
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> decide
    · rcases j with _ | j
      · cases Option.some.inj found
        obtain rfl := List.mem_singleton.mp member
        decide
      · simp [footprints] at found
  · simp [HeapletView.privateAt, view]

private def callBody (side : Bool) : Source.Expr :=
  Allocation.callBody (.var "c") (.pointer (1, 0) 1) (.val []) (.val []) side

private def afterCall (side : Bool) : Source.Expr :=
  .letE (some "c") (.val [.callId 1]) (callBody side)

private def afterMain (side : Bool) : Thread :=
  asThread ((callBody side).bindResult (some "c") (.val [.callId 1]))

private def afterFirst : Sparse.State :=
  overwrite (Entry.initCall initial) p.location (.integer 20)

private def afterSecond : Sparse.State :=
  overwrite afterFirst q.location (.integer 30)

private def written : Sparse.State :=
  overwrite afterSecond additional.location (.integer 40)

private def finalPool (side : Bool) : Example18.Pool :=
  pool (afterMain side, written) [.inr (.val []), .inr (.val [])]

private theorem actual_schedule (side : Bool) :
    PoolSteps (Scheduled.Step program) (initialPool side) [0, 1, 2, 1, 0, 1, 2, 1] (finalPool side) := by
  have initEdge : Scheduled.Step program initial
      (Allocation.entryExpr (.pointer (1, 0) 1) (.val []) (.val []) side)
      (.inl (afterCall side)) (Entry.initCall initial) :=
    ⟨_, ⟨[.letRhs (some "c") (callBody side)], _, _, rfl, rfl, .inl (.entry (.initCallIS _))⟩, rfl⟩
  have permitP : StablePermit p (Entry.initCall initial) :=
    Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.preserve
      (before := initial) ⟨rfl, rfl⟩ (permit (b := 2) (by decide))
  have permitQ : StablePermit q afterFirst :=
    Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.preserve
      (before := initial) ⟨rfl, rfl⟩ (permit (b := 3) (by decide))
  have permitAdditional : StablePermit additional afterSecond :=
    Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.preserve
      (before := initial) ⟨rfl, rfl⟩ (permit (b := 4) (by decide))
  have first := PhaseScheduler.Peer.store_step (program := program) (.integer 20) secondStore permitP.toPermit
  have second := PhaseScheduler.Peer.store_step (program := program) (.integer 30) (.val []) permitQ.toPermit
  have third := PhaseScheduler.Peer.store_step (program := program) (.integer 40) (.val []) permitAdditional.toPermit
  have advance := Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps.let_step
    (program := program) afterSecond secondStore
  have discard := Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps.let_step
    (program := program) written (.val [])
  have binder : Scheduled.Step program afterSecond (afterCall side) (afterMain side) afterSecond :=
    ⟨_, ⟨[], _, _, rfl, rfl, .inl (.entry (.copyBind (.bind rfl)))⟩, rfl⟩
  refine .cons (.run (i := 0) rfl initEdge) ?_
  refine .cons (.run (i := 1) rfl ((Scheduled.activation_step_iff ⟨_, _, first⟩).mpr first)) ?_
  refine .cons (.run (i := 2) rfl ((Scheduled.activation_step_iff ⟨_, _, second⟩).mpr second)) ?_
  refine .cons (.run (i := 1) rfl ((Scheduled.activation_step_iff ⟨_, _, advance⟩).mpr advance)) ?_
  refine .cons (.run (i := 0) rfl binder) ?_
  refine .cons (.run (i := 1) rfl ((Scheduled.activation_step_iff ⟨_, _, third⟩).mpr third)) ?_
  refine .cons (.run (i := 2) rfl ((Scheduled.activation_step_iff ⟨_, _, discard⟩).mpr discard)) ?_
  exact .cons (.run (i := 1) rfl ((Scheduled.activation_step_iff ⟨_, _, discard⟩).mpr discard)) .refl

example : PoolSteps (Scheduled.Step program) (initialPool true) [0, 1, 2, 1, 0, 1, 2, 1] (finalPool true) ∧
    PoolSteps (Scheduled.Step program) (initialPool false) [0, 1, 2, 1, 0, 1, 2, 1] (finalPool false) ∧
    (finalPool true).state.heap p.location = some (.integer 20) ∧
    (finalPool true).state.heap q.location = some (.integer 30) ∧
    (finalPool true).state.heap additional.location = some (.integer 40) ∧
    (finalPool true).threads[1]? = some (.inr (.val [])) ∧
    (finalPool true).threads[2]? = some (.inr (.val [])) :=
  ⟨actual_schedule true, actual_schedule false, rfl, rfl, rfl, rfl, rfl⟩

example (safe : PoolSafe (Scheduled.Step program) (initialPool false)) :
    ∃ is last, MatchesSchedule [0, 1, 2, 1, 0, 1, 2, 1] is ∧
      PoolSteps (Scheduled.Step program) (initialPool false) is last ∧
      last.threads[1]? = some (.inr (.val [])) ∧ last.threads[2]? = some (.inr (.val [])) := by
  obtain ⟨_, policy, programs, related⟩ := concrete_related
  let sim := simulation _ footprints programs policy
  obtain ⟨is, last, run, after, aligned, _⟩ := sim.matchSteps related safe (actual_schedule true)
  obtain ⟨_, foundP, _, rfl, _⟩ := returns after (i := 1) (v := .val []) rfl
  obtain ⟨_, foundQ, _, rfl, _⟩ := returns after (i := 2) (v := .val []) rfl
  exact ⟨is, last, aligned, run, foundP, foundQ⟩

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
