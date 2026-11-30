module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open PhaseScheduler (Model)
open OpenCall (seq)

/-- A finite fork plan with a script or another fork on either side.
Each constructor describes one actual fork. -/
inductive Plan where
  | last (parent child : Footprint) (parentT parentS childT childS : Source.Expr)
  | spawn (parent : Footprint) (parentT parentS : Source.Expr) (child : Plan)
  | resume (parent : Plan) (child : Footprint) (childT childS : Source.Expr)
  | branch (parent child : Plan)

@[expose] def Plan.shallow : Plan → Family.Plan
  | .last parent child parentT parentS childT childS => ⟨parent, child, parentT, parentS, childT, childS⟩
  | .spawn parent parentT parentS child =>
    let c := child.shallow
    ⟨parent, c.parent ++ c.child, parentT, parentS,
      seq (.fork c.childT) c.parentT, seq (.fork c.childS) c.parentS⟩
  | .resume parent child childT childS =>
    let p := parent.shallow
    ⟨p.parent ++ p.child, child,
      seq (.fork p.childT) p.parentT, seq (.fork p.childS) p.parentS, childT, childS⟩
  | .branch parent child =>
    let p := parent.shallow
    let c := child.shallow
    ⟨p.parent ++ p.child, c.parent ++ c.child,
      seq (.fork p.childT) p.parentT, seq (.fork p.childS) p.parentS,
      seq (.fork c.childT) c.parentT, seq (.fork c.childS) c.parentS⟩

@[expose] def Plan.parentNext : Plan → Option Plan
  | .last .. | .spawn .. => none
  | .resume parent _ _ _ | .branch parent _ => some parent

@[expose] def Plan.next : Plan → Option Plan
  | .last .. | .resume .. => none
  | .spawn _ _ _ child | .branch _ child => some child

@[expose] def Plan.births : Plan → Nat
  | .last .. => 1
  | .spawn _ _ _ child => child.births + 1
  | .resume parent _ _ _ => parent.births + 1
  | .branch parent child => parent.births + child.births + 1

@[expose] def Plan.target (plan : Plan) : Source.Expr :=
  seq (.fork plan.shallow.childT) plan.shallow.parentT

@[expose] def Plan.source (plan : Plan) : Source.Expr :=
  seq (.fork plan.shallow.childS) plan.shallow.parentS

/-- The fork leaves its poison to be discarded by the surrounding let. -/
@[expose] def Plan.discard (e : Source.Expr) : Source.Expr := seq (.val [.poison]) e

@[expose] def Plan.Separate (parent child : Footprint) : Prop :=
  ∀ {p q : Sparse.Place}, p ∈ parent → q ∈ child → p.location.1 ≠ q.location.1

/-- Each split separates the full footprints of the two continuations.
Both subplans are certified before the fork can run. -/
@[expose] def Plan.Certified (r : OpenCall.ScalarRel) : Plan → Prop
  | .last parent child parentT parentS childT childS =>
    Script r parent parentT parentS ∧ Plan.Separate parent child ∧ Script r child childT childS
  | .spawn parent parentT parentS child =>
    Script r parent parentT parentS ∧ Plan.Separate parent (child.shallow.parent ++ child.shallow.child) ∧
      child.Certified r
  | .resume parent child childT childS =>
    parent.Certified r ∧ Plan.Separate (parent.shallow.parent ++ parent.shallow.child) child ∧
      Script r child childT childS
  | .branch parent child =>
    parent.Certified r ∧ Plan.Separate (parent.shallow.parent ++ parent.shallow.child)
      (child.shallow.parent ++ child.shallow.child) ∧ child.Certified r

abbrev Plans := List (Option Plan)

/-- Only used to hide fork redexes in the existing no-fork proof view. -/
@[expose] def maskPlans (plans : Plans) : Family.Plans :=
  plans.map (Option.map Plan.shallow)

@[expose] def consume (plans : Plans) (j : Nat) (plan : Plan) : Plans :=
  plans.set j plan.parentNext ++ [plan.next]

/-- Include the certified descendants that have no physical slot yet. -/
@[expose] def remaining (plans : Plans) : Nat :=
  (plans.map fun p => (p.map Plan.births).getD 0).sum

/-- A pending plan is either ready at the fork or still under the
poison discard left by the previous fork at the same physical index. -/
@[expose] def PendingCode (plan : Plan) (t s : Option Thread) : Prop :=
  (t = some (.inl plan.target) ∧ s = some (.inl plan.source)) ∨
    (t = some (.inl (Plan.discard plan.target)) ∧ s = some (.inl (Plan.discard plan.source)))

structure Pending (r : OpenCall.ScalarRel) (fs : List Footprint) (j : Nat) (plan : Plan) (t s : Pool) : Prop where
  certified : plan.Certified r
  footprint : fs[j]? = some (plan.shallow.parent ++ plan.shallow.child)
  code : PendingCode plan t.threads[j + 1]? s.threads[j + 1]?

@[expose] def view (site : Site) (plans : Plans) (p : Pool) : Pool :=
  Family.mask (maskPlans plans) (park site p)

structure Related (m : Model) (site : Site) (fs : List Footprint) (plans : Plans) (t s : Pool) : Prop where
  length : plans.length = fs.length
  framed : Aliases.Related m fs (view site plans t) (view site plans s)
  loopPlace : fs[site.peer]? = some [site.place]
  loopOrdinary : plans[site.peer]? = some none
  loop : Cycling site t.threads[site.peer + 1]? s.threads[site.peer + 1]?
  atPending : ∀ {j plan}, plans[j]? = some (some plan) → Pending m.scalarRel fs j plan t s

structure InitialPeers (r : OpenCall.ScalarRel) (site : Site) (fs : List Footprint) (plans : Plans) (t s : Pool) : Prop where
  length : plans.length = fs.length
  frames : Frames r fs (view site plans t) (view site plans s)
  loopPlace : fs[site.peer]? = some [site.place]
  loopOrdinary : plans[site.peer]? = some none
  loop : Cycling site t.threads[site.peer + 1]? s.threads[site.peer + 1]?
  atPending : ∀ {j plan}, plans[j]? = some (some plan) → Pending r fs j plan t s

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
