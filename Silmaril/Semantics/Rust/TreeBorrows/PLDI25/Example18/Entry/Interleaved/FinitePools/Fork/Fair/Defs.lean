module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair

/-- Fair coverage is measured at the starting pool of a round. -/
@[expose] def Covers (p : Pool) (schedule : List Nat) : Prop :=
  ∀ i, activeAt p i → i ∈ schedule

/-- The fixed scheduler's round presentation, over the existing growing
pool steps. No restriction is placed on when within a round a fork runs. -/
structure Run (program : OpenCall.Program) (initial : Pool) where
  pool : Nat → Pool
  schedule : Nat → List Nat
  start : pool 0 = initial
  steps : ∀ n, Finite.Steps program (pool n) (schedule n) (pool (n + 1))
  nonempty : ∀ n, schedule n ≠ []

@[expose] def Run.Fair {program : OpenCall.Program} {initial : Pool} (run : Run program initial) : Prop :=
  ∀ n, Covers (run.pool n) (run.schedule n)

/-- Obligations for the existing ranked reblocking argument on physical
fork steps. The relation may carry the current footprints and certificates. -/
structure RankedSimulation (targetProgram sourceProgram : OpenCall.Program) where
  related : Pool → Pool → Prop
  active : ∀ {t s i}, related t s → activeAt s i → activeAt t i
  step : ∀ {t s t' i spawned}, related t s → Finite.Safe sourceProgram s →
    Step targetProgram t i spawned t' →
    ∃ n s', Finite.Steps sourceProgram s (List.replicate n i) s' ∧ related t' s' ∧
      (n = 0 → spawned = [] ∧
        PhaseScheduler.Peer.Adapter.physicalRank t' i < PhaseScheduler.Peer.Adapter.physicalRank t i)

/-- The first selection of the pending parent splits the round at the
actual birth. Prefix and suffix align independently around one source
fork. The appended child uses the old pool length as its physical index. -/
structure BirthRound (m : PhaseScheduler.Model) (fs : List Footprint) (j : Nat)
    (parent child : Footprint) (childT childS : Source.Expr) (t s lastT : Pool) (schedule : List Nat) where
  before : List Nat
  after : List Nat
  sourceBefore : List Nat
  sourceAfter : List Nat
  preT : Pool
  preS : Pool
  bornT : Pool
  bornS : Pool
  lastS : Pool
  order : schedule = before ++ (j + 1) :: after
  first : j + 1 ∉ before
  firstSource : j + 1 ∉ sourceBefore
  beforeTarget : Finite.Steps m.targetProgram t before preT
  beforeSource : Finite.Steps m.sourceProgram s sourceBefore preS
  beforeAligned : PhaseScheduler.Peer.Adapter.MatchesSchedule before sourceBefore
  beforeLength : preT.threads.length = t.threads.length
  baseLength : t.threads.length = fs.length + 1
  originalLength : s.threads.length = t.threads.length
  birth : Step m.targetProgram preT (j + 1) [childT] bornT
  pairedBirth : Matched m.sourceProgram (j + 1) childT childS preT preS bornT bornS
  afterTarget : Finite.Steps m.targetProgram bornT after lastT
  afterSource : Finite.Steps m.sourceProgram bornS sourceAfter lastS
  afterAligned : PhaseScheduler.Peer.Adapter.MatchesSchedule after sourceAfter
  policy : Policy m (splitFootprints fs j parent child)
  settled : Aliases.Related m (splitFootprints fs j parent child) lastT lastS

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair
