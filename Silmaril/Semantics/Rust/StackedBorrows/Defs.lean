module

public import Init

/-!
# Stacked Borrows for one location

Ralf Jung, Hoang-Hai Dang, Jeehoon Kang, and Derek Dreyer, *Stacked Borrows: An Aliasing
Model for Rust*, POPL 2020, <https://doi.org/10.1145/3371109>.
The authors' [paper PDF](https://plv.mpi-sws.org/rustbelt/stacked-borrows/paper.pdf) has
SHA-256 `a342838a2c5c566e0374cad1f583837ed9c8abb68b62ec5ecc076c469c5d3439`.

We use §6.1 Figure 2 (`OS-access`, `OS-retag`), §6.2 Figure 3 (`AccessWrite` with a
`Unique` granting item), and §6.3 Figure 4 (`Reborrow`/`GrantTag`) at a single allocated
location. All stack items have `Unique` permission and no protector. The only retag is
`Default` on `Ref(Mutable)` at this location. It has the stack effect of a write through
the old tag, then pushes an item with a fresh tag. The only access is a write covering the
whole location. Reads (which disable `Unique` items in Figure 3), shared permissions,
raw and untagged pointers, protectors, two-phase borrows, and allocation/deallocation
events are outside this fragment.

The initial stack is the singleton of §3.2, with tag `0`; a counter issues subsequent
tags even if earlier tags have been removed. The list stores the top first, reversing
the paper's order. A tag stands for a pointer at the sole location. We add an initialized
integer cell and write payloads locally, since §6.1 delegates values to the surrounding
semantics. Retags return their new tag and writes return an acknowledgement. A missing
granting item is an explicit fault, representing the failed access premise. Traces can
use only previously issued tags, including invalidated ones, and execution stops at the
first fault.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows

/-- The numeric identifier of a tagged pointer to the sole location. -/
abbrev Tag := Nat

structure State where
  value : Int
  /-- The live unique tags, top first. -/
  stack : List Tag
  /-- The first unissued tag. Keep it even when writes remove tags. -/
  nextTag : Tag
  deriving DecidableEq, Repr

/-- The already allocated location with its initial value and root tag `0`. -/
def State.initial (value : Int) : State := ⟨value, [0], 1⟩

inductive Action where
  | retag (parent : Tag)
  | write (tag : Tag) (value : Int)
  deriving DecidableEq, Repr

/-- The preexisting tag used by the action. -/
def Action.tag : Action → Tag
  | .retag parent => parent
  | .write tag _ => tag

/-- An action can refer to any issued tag. Whether it still grants access is a step check. -/
def Action.admitted (action : Action) (nextTag : Tag) : Bool :=
  decide (action.tag < nextTag)

inductive Observation where
  | retagged (tag : Tag)
  | wrote
  deriving DecidableEq, Repr

inductive Fault where
  | noGrantingItem (tag : Tag)
  deriving DecidableEq, Repr

/-- Find the granting item, keeping it and all items below it. -/
def writeStack (tag : Tag) : List Tag → Option (List Tag)
  | [] => none
  | head :: tail => if head = tag then some (head :: tail) else writeStack tag tail

/-- Execute an action on a state reached from `State.initial`. A retag has the stack
effect of a write but keeps the cell value. An error returns no updated state. -/
def step (state : State) (action : Action) : Except Fault (Observation × State) :=
  match writeStack action.tag state.stack with
  | none => .error (.noGrantingItem action.tag)
  | some stack =>
    match action with
    | .retag _ =>
      .ok (.retagged state.nextTag, { state with
        stack := state.nextTag :: stack
        nextTag := state.nextTag + 1 })
    | .write _ value => .ok (.wrote, { state with stack := stack, value := value })

/-- Check tag references relative to a starting fresh counter. Each planned retag reserves
the next tag for references later in the trace. Execution reaches those references only if
the retag succeeds. The check permits faults on previously issued tags. -/
def admittedFrom (nextTag : Tag) : List Action → Bool
  | [] => true
  | action :: rest =>
    action.admitted nextTag &&
      match action with
      | .retag _ => admittedFrom (nextTag + 1) rest
      | .write _ _ => admittedFrom nextTag rest

/-- A trace from `State.initial` whose tag references are in scope. -/
def AdmittedTrace (actions : List Action) : Prop := admittedFrom 1 actions = true

/-- Execute actions in order, retaining observations before the first fault. For runs
from `State.initial`, use `AdmittedTrace` to check that the actions refer to issued tags. -/
def run (state : State) : List Action → List Observation × Except Fault State
  | [] => ([], .ok state)
  | action :: rest =>
    match step state action with
    | .error fault => ([], .error fault)
    | .ok (observation, next) =>
      let (observations, outcome) := run next rest
      (observation :: observations, outcome)

end Silmaril.Semantics.Rust.StackedBorrows
