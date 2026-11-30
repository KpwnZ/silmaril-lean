module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open PhaseScheduler (Model)
open OpenCall (seq)

/-- Each fork parent continues with a finite script. Its child can continue
with another certified fork, with arbitrary finite descendant depth. -/
inductive Plan where
  | last (parent child : Footprint) (parentT parentS childT childS : Source.Expr)
  | spawn (parent : Footprint) (parentT parentS : Source.Expr) (child : Plan)

@[expose] def Plan.shallow : Plan → Family.Plan
  | .last parent child parentT parentS childT childS => ⟨parent, child, parentT, parentS, childT, childS⟩
  | .spawn parent parentT parentS child =>
    let c := child.shallow
    ⟨parent, c.parent ++ c.child, parentT, parentS,
      seq (.fork c.childT) c.parentT, seq (.fork c.childS) c.parentS⟩

@[expose] def Plan.next : Plan → Option Plan
  | .last .. => none
  | .spawn _ _ _ child => some child

@[expose] def Plan.births : Plan → Nat
  | .last .. => 1
  | .spawn _ _ _ child => child.births + 1

/-- Accept only block-disjoint parent and child footprints at every split.
A finite script is checked separately at each ordinary continuation. -/
@[expose] def Plan.Certified (r : OpenCall.ScalarRel) : Plan → Prop
  | .last parent child parentT parentS childT childS =>
    Script r parent parentT parentS ∧
      (∀ {p q : Sparse.Place}, p ∈ parent → q ∈ child → p.location.1 ≠ q.location.1) ∧
      Script r child childT childS
  | .spawn parent parentT parentS child =>
    Script r parent parentT parentS ∧
      (∀ {p q : Sparse.Place}, p ∈ parent → q ∈ child.shallow.parent ++ child.shallow.child →
        p.location.1 ≠ q.location.1) ∧ child.Certified r

abbrev Plans := List (Option Plan)

/-- Only used to hide fork redexes in the existing no-fork proof view. -/
@[expose] def maskPlans (plans : Plans) : Family.Plans :=
  plans.map (Option.map Plan.shallow)

@[expose] def consume (plans : Plans) (j : Nat) (plan : Plan) : Plans :=
  plans.set j none ++ [plan.next]

/-- Include the certified descendants that have no physical slot yet. -/
@[expose] def remaining (plans : Plans) : Nat :=
  (plans.map fun p => (p.map Plan.births).getD 0).sum

structure Pending (r : OpenCall.ScalarRel) (fs : List Footprint) (j : Nat) (plan : Plan) (t s : Pool) : Prop where
  certified : plan.Certified r
  footprint : fs[j]? = some (plan.shallow.parent ++ plan.shallow.child)
  target : t.threads[j + 1]? = some (.inl (seq (.fork plan.shallow.childT) plan.shallow.parentT))
  source : s.threads[j + 1]? = some (.inl (seq (.fork plan.shallow.childS) plan.shallow.parentS))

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
