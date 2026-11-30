module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open PhaseScheduler (Model)
open OpenCall (seq)

/-- One access in a finite prefix. Reads copy one byte and discard the
result. Writes use literal paired scalars. -/
inductive PrefixOp where
  | read (place : Sparse.Place)
  | write (place : Sparse.Place) (target source : Sparse.Scalar)

abbrev AccessPrefix := List PrefixOp

@[expose] def AccessPrefix.code (target : Bool) : AccessPrefix → Source.Expr → Source.Expr
  | [], rest => rest
  | .read p :: ops, rest => seq (.copy (.place p)) (code target ops rest)
  | .write p v w :: ops, rest => seq (Callee.store p (if target then v else w)) (code target ops rest)

@[expose] def AccessPrefix.Certified (r : OpenCall.ScalarRel) (fp : Footprint) : AccessPrefix → Prop
  | [] => True
  | .read p :: ops => p ∈ fp ∧ Certified r fp ops
  | .write p v w :: ops => p ∈ fp ∧ r v w ∧ Certified r fp ops

/-- Residual paired code en route to a specific fork. A binding can discard
the previous fork's poison, a store result or a byte copied by this prefix. -/
inductive PrefixCode (r : OpenCall.ScalarRel) (fp : Footprint) (forkT forkS : Source.Expr) :
    Source.Expr → Source.Expr → Prop where
  | ready : PrefixCode r fp forkT forkS forkT forkS
  | read {p t s} : p ∈ fp → PrefixCode r fp forkT forkS t s →
      PrefixCode r fp forkT forkS (seq (.copy (.place p)) t) (seq (.copy (.place p)) s)
  | write {p v w t s} : p ∈ fp → r v w → PrefixCode r fp forkT forkS t s →
      PrefixCode r fp forkT forkS (seq (Callee.store p v) t) (seq (Callee.store p w) s)
  | bind {v w t s} : PrefixCode r fp forkT forkS t s →
      PrefixCode r fp forkT forkS (seq (.val [v]) t) (seq (.val [w]) s)

/-- A finite fork plan with a script or another plan on either side.
A certified access prefix can precede any fork. -/
inductive Plan where
  | last (parent child : Footprint) (parentT parentS childT childS : Source.Expr)
  | spawn (parent : Footprint) (parentT parentS : Source.Expr) (child : Plan)
  | resume (parent : Plan) (child : Footprint) (childT childS : Source.Expr)
  | branch (parent child : Plan)
  | prefixed (ops : AccessPrefix) (tail : Plan)

structure CompiledPlan where
  fork : Family.Plan
  target : Source.Expr
  source : Source.Expr

@[expose] def CompiledPlan.ofFork (fork : Family.Plan) : CompiledPlan :=
  ⟨fork, seq (.fork fork.childT) fork.parentT, seq (.fork fork.childS) fork.parentS⟩

@[expose] def Plan.compile : Plan → CompiledPlan
  | .last parent child parentT parentS childT childS =>
    .ofFork ⟨parent, child, parentT, parentS, childT, childS⟩
  | .spawn parent parentT parentS child =>
    let c := child.compile
    .ofFork ⟨parent, c.fork.parent ++ c.fork.child, parentT, parentS, c.target, c.source⟩
  | .resume parent child childT childS =>
    let p := parent.compile
    .ofFork ⟨p.fork.parent ++ p.fork.child, child, p.target, p.source, childT, childS⟩
  | .branch parent child =>
    let p := parent.compile
    let c := child.compile
    .ofFork ⟨p.fork.parent ++ p.fork.child, c.fork.parent ++ c.fork.child,
      p.target, p.source, c.target, c.source⟩
  | .prefixed ops tail =>
    let c := tail.compile
    ⟨c.fork, ops.code true c.target, ops.code false c.source⟩

@[expose] def Plan.shallow (plan : Plan) : Family.Plan := plan.compile.fork
@[expose] def Plan.target (plan : Plan) : Source.Expr := plan.compile.target
@[expose] def Plan.source (plan : Plan) : Source.Expr := plan.compile.source

@[expose] def Plan.forkTarget (plan : Plan) : Source.Expr := (CompiledPlan.ofFork plan.shallow).target
@[expose] def Plan.forkSource (plan : Plan) : Source.Expr := (CompiledPlan.ofFork plan.shallow).source
@[expose] def Plan.footprint (plan : Plan) : Footprint := plan.shallow.parent ++ plan.shallow.child

@[expose] def Plan.parentNext : Plan → Option Plan
  | .last .. | .spawn .. => none
  | .resume parent _ _ _ | .branch parent _ => some parent
  | .prefixed _ tail => tail.parentNext

@[expose] def Plan.next : Plan → Option Plan
  | .last .. | .resume .. => none
  | .spawn _ _ _ child | .branch _ child => some child
  | .prefixed _ tail => tail.next

@[expose] def Plan.births : Plan → Nat
  | .last .. => 1
  | .spawn _ _ _ child => child.births + 1
  | .resume parent _ _ _ => parent.births + 1
  | .branch parent child => parent.births + child.births + 1
  | .prefixed _ tail => tail.births

/-- The fork leaves its poison to be discarded by the surrounding let. -/
@[expose] def Plan.discard (e : Source.Expr) : Source.Expr := seq (.val [.poison]) e

@[expose] def Plan.Separate (parent child : Footprint) : Prop :=
  ∀ {p q : Sparse.Place}, p ∈ parent → q ∈ child → p.location.1 ≠ q.location.1

/-- Each split separates the full footprints of the two continuations.
Each prefix is certified against its current, unsplit footprint. -/
@[expose] def Plan.Certified (r : OpenCall.ScalarRel) : Plan → Prop
  | .last parent child parentT parentS childT childS =>
    Script r parent parentT parentS ∧ Plan.Separate parent child ∧ Script r child childT childS
  | .spawn parent parentT parentS child =>
    Script r parent parentT parentS ∧ Plan.Separate parent child.footprint ∧ child.Certified r
  | .resume parent child childT childS =>
    parent.Certified r ∧ Plan.Separate parent.footprint child ∧ Script r child childT childS
  | .branch parent child =>
    parent.Certified r ∧ Plan.Separate parent.footprint child.footprint ∧ child.Certified r
  | .prefixed ops tail => ops.Certified r tail.footprint ∧ tail.Certified r

abbrev Plans := List (Option Plan)

/-- Only used to hide fork redexes in the existing no-fork proof view. -/
@[expose] def maskPlans (plans : Plans) : Family.Plans :=
  plans.map (Option.map Plan.shallow)

@[expose] def consume (plans : Plans) (j : Nat) (plan : Plan) : Plans :=
  plans.set j plan.parentNext ++ [plan.next]

/-- Include the certified descendants that have no physical slot yet. -/
@[expose] def remaining (plans : Plans) : Nat :=
  (plans.map fun p => (p.map Plan.births).getD 0).sum

/-- The current code stays live at the same slot until the certified fork.
The plan and its outstanding birth count are independent of prefix progress. -/
@[expose] def PendingCode (r : OpenCall.ScalarRel) (plan : Plan) (t s : Option Thread) : Prop :=
  ∃ eT eS, t = some (.inl eT) ∧ s = some (.inl eS) ∧
    PrefixCode r plan.footprint plan.forkTarget plan.forkSource eT eS

structure Pending (r : OpenCall.ScalarRel) (fs : List Footprint) (j : Nat) (plan : Plan) (t s : Pool) : Prop where
  certified : plan.Certified r
  footprint : fs[j]? = some plan.footprint
  code : PendingCode r plan t.threads[j + 1]? s.threads[j + 1]?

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
