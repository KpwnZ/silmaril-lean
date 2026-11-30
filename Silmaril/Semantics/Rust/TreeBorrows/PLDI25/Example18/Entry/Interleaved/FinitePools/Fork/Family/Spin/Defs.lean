module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin

open PhaseScheduler (Model PostExit)

structure Site where
  peer : Nat
  place : Sparse.Place
  targetValue : Sparse.Scalar
  sourceValue : Sparse.Scalar

abbrev Tables (m : Model) (site : Site) :=
  Readers.Loop.Tables m site.place site.targetValue site.sourceValue

/-- The exact recursive peer phases. Each phase has a real ordinary step. -/
inductive Cycling (site : Site) : Option Thread → Option Thread → Prop where
  | call : Cycling site (some (.inl Readers.Loop.call)) (some (.inl Readers.Loop.call))
  | write : Cycling site (some (.inl (Readers.Loop.body site.place site.targetValue)))
      (some (.inl (Readers.Loop.body site.place site.sourceValue)))
  | discard : Cycling site (some (.inl Readers.Loop.discard)) (some (.inl Readers.Loop.discard))

/-- Hide the recursive thread only when applying the finite family
certificates. Its slot, footprint and actual shared state remain present. -/
@[expose] def park (site : Site) (p : Pool) : Pool :=
  p.replace (site.peer + 1) (.inr (.val [])) p.state

/-- The stopped caller retains its post-exit state relation. The runtime
table is the actual one, including spin, which needs no caller dispatch. -/
structure Related (m : Model) (site : Site) (fs : List Footprint) (plans : Plans) (t s : Pool) : Prop where
  family : Family.Related m fs plans (park site t) (park site s)
  loopPlace : fs[site.peer]? = some [site.place]
  loopOrdinary : plans[site.peer]? = some none
  loop : Cycling site t.threads[site.peer + 1]? s.threads[site.peer + 1]?
  mainT : t.threads[0]? = some (.inr (.val []))
  mainS : s.threads[0]? = some (.inr (.val []))
  post : PostExit m t.state s.state

namespace Entry

open Family (Plans Plan mask)

/-- Install the loop in the physical runtime. The finite caller is
certified against the base model's straight-line tables. -/
@[expose] def installed (m : Model) (site : Site) : Model :=
  { m with
    targetProgram := Readers.Loop.install m.targetProgram site.place site.targetValue
    sourceProgram := Readers.Loop.install m.sourceProgram site.place site.sourceValue }

structure Programs (m : Model) (site : Site) : Prop where
  caller : PhaseScheduler.RelatedPrograms m
  targetFree : m.targetProgram "spin" = none
  sourceFree : m.sourceProgram "spin" = none
  values : m.scalarRel site.targetValue site.sourceValue

/-- Only the finite matching proof uses the parked view. In the
physical pool the loop and pending fork parents remain selectable.
Slot zero may be in any checked aliased caller phase. -/
structure Related (m : Model) (site : Site) (fs : List Footprint) (plans : Plans) (t s : Pool) : Prop where
  family : Family.Related m fs plans (park site t) (park site s)
  loopPlace : fs[site.peer]? = some [site.place]
  loopOrdinary : plans[site.peer]? = some none
  loop : Cycling site t.threads[site.peer + 1]? s.threads[site.peer + 1]?

/-- Initial peer certificates supplied independently of the caller's
fresh temporary block. Pending parents and the loop still occupy their
actual physical indices. -/
structure InitialPeers (r : OpenCall.ScalarRel) (site : Site) (fs : List Footprint)
    (plans : Plans) (t s : Pool) : Prop where
  length : plans.length = fs.length
  frames : Frames r fs (mask plans (park site t)) (mask plans (park site s))
  loopPlace : fs[site.peer]? = some [site.place]
  loopOrdinary : plans[site.peer]? = some none
  loop : Cycling site t.threads[site.peer + 1]? s.threads[site.peer + 1]?
  pending : ∀ {j : Nat} {plan : Plan}, plans[j]? = some (some plan) →
    Split fs j plan.parent plan.child ∧
    (park site t).threads[j + 1]? = some (.inl (OpenCall.seq (.fork plan.childT) plan.parentT)) ∧
    (park site s).threads[j + 1]? = some (.inl (OpenCall.seq (.fork plan.childS) plan.parentS)) ∧
    Script r plan.parent plan.parentT plan.parentS ∧ Script r plan.child plan.childT plan.childS

end Entry

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin
