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

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin
