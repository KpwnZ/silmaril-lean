module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ThreadStep.Defs

/-!
# Observable behavior of a POPL20 thread

[The frozen behavior generator](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/sim/behavior.v#L15-65)
observes exact results, including places, and infinite silent reduction.
A stuck configuration admits either observation, with any result in the return case.
Thread reduction hides the primitive event and spawn lists.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

inductive Observation where
  | returned (result : Result)
  | infinite

def Returns (config : ThreadConfig) (result : Result) : Prop :=
  config.1.toResult = some result

def Terminal (config : ThreadConfig) : Prop :=
  ∃ result, Returns config result

def Reducible (fns : FunctionEnv) (config : ThreadConfig) : Prop :=
  ∃ next, ThreadStep fns config next

def Stuck (fns : FunctionEnv) (config : ThreadConfig) : Prop :=
  ¬ Terminal config ∧ ¬ Reducible fns config

/-- Frozen [`never_stuck`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/defs.v#L100-102). -/
def NeverStuck (fns : FunctionEnv) (config : ThreadConfig) : Prop :=
  ∀ next, ThreadStep.RTC fns config next → Terminal next ∨ Reducible fns next

/-- Each constructor includes the finite prefix of the source's `behave_`.
The recursive clause takes an actual thread step after that prefix. -/
coinductive Behaves (fns : FunctionEnv) : ThreadConfig → Observation → Prop where
  | stuck {start stop obs} (steps : ThreadStep.RTC fns start stop) (dead : Stuck fns stop) :
      Behaves fns start obs
  | returned {start stop result} (steps : ThreadStep.RTC fns start stop)
      (ret : Returns stop result) : Behaves fns start (.returned result)
  | silent {start stop next} (steps : ThreadStep.RTC fns start stop)
      (step : ThreadStep fns stop next) (rest : Behaves fns next .infinite) :
      Behaves fns start .infinite

/-- The frozen [`init_expr` and `init_state`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/defs.v#L104-105). -/
def ThreadConfig.initial : ThreadConfig :=
  (.call (.value [.fnPtr "main"]) [], State.initial)

/-- Frozen `behave_prog` starts by calling the nullary entry point. -/
def BehavesProgram (fns : FunctionEnv) (obs : Observation) : Prop :=
  Behaves fns ThreadConfig.initial obs

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
