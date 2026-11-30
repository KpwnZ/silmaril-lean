module

/-!
# RustBelt's sequential `Cell` example

Jung, Jourdan, Krebbers, and Dreyer, *RustBelt: Securing the Foundations of the
Rust Programming Language*, POPL 2018, <https://doi.org/10.1145/3158154>.
§2.5.1 gives the aliasing example and the `get`/`set` interface. §4.3 and §5.3
(Fig. 5) explain ordinary read-only sharing. §6.1 (Fig. 6) explains why `Cell`
has a different sharing predicate that lets its library operations access the
contents for the duration of a call.

This operational fragment starts with allocated words and shared handles.
Slots are tagged by the shared interface they offer. The initial state supplies
the result of allocation and sharing, including aliases. Words are 32-bit
patterns, following the paper's `i32` example. The store holds the contents and
`get` returns a word by value. A single sequential step represents a whole call
to `get` or `set` and exposes only its return value.

The scope is a fixed store with a single thread and whole-word reads and
replacements. It abstracts away allocation, borrowing and lifetime management,
the library's internal code, and the paper's logical permissions.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt

abbrev Word := BitVec 32

/-- An abstract index into the store. -/
abbrev Location := Nat

/-- An index into the shared handle table. -/
abbrev Handle := Nat

inductive Slot where
  | ordinary (value : Word)
  | cell (value : Word)
  deriving DecidableEq, Repr

structure State where
  /-- Distinct handle indices may name the same location. -/
  handles : List Location
  slots : List Slot
  deriving DecidableEq, Repr

/-- Read-only view of the ordinary slots, indexed by location. -/
def State.ordinaryWord (state : State) (location : Location) : Option Word :=
  match state.slots[location]? with
  | some (.ordinary value) => some value
  | _ => none

inductive Operation where
  | read
  | get
  | set (value : Word)
  /-- An attempted direct write through a shared handle. -/
  | write (value : Word)
  deriving DecidableEq, Repr

structure Action where
  handle : Handle
  operation : Operation
  deriving DecidableEq, Repr

inductive Observation where
  | value (word : Word)
  | unit
  deriving DecidableEq, Repr

/-- Model-level rejections for unresolved handles or disallowed operations. -/
inductive Fault where
  | unknownHandle (handle : Handle)
  | missingSlot (location : Location)
  | expectedOrdinary (handle : Handle)
  | expectedCell (handle : Handle)
  | writeThroughShared (handle : Handle)
  deriving DecidableEq, Repr

/-- Resolve the handle and slot before checking the operation. A fault has no
successor state. Successful reads return a copy and successful sets return unit. -/
def step (state : State) (action : Action) : Except Fault (State × Observation) :=
  match state.handles[action.handle]? with
  | none => .error (.unknownHandle action.handle)
  | some location =>
    match state.slots[location]? with
    | none => .error (.missingSlot location)
    | some slot =>
      match action.operation, slot with
      | .read, .ordinary value | .get, .cell value => .ok (state, .value value)
      | .set value, .cell _ =>
        .ok ({ state with slots := state.slots.set location (.cell value) }, .unit)
      | .write _, _ => .error (.writeThroughShared action.handle)
      | .read, .cell _ => .error (.expectedOrdinary action.handle)
      | .get, .ordinary _ | .set _, .ordinary _ => .error (.expectedCell action.handle)

/-- Execute a sequence from left to right, returning its final state and one
observation per action on success, or the first fault. -/
def run (state : State) : List Action → Except Fault (State × List Observation)
  | [] => .ok (state, [])
  | action :: rest =>
    match step state action with
    | .error fault => .error fault
    | .ok (next, observation) =>
      match run next rest with
      | .error fault => .error fault
      | .ok (final, observations) => .ok (final, observation :: observations)

/-- A finite sequence is admitted with the given final state and observations
when every action succeeds in the state produced by its predecessor. -/
def AdmittedTrace (initial : State) (actions : List Action) (final : State)
    (observations : List Observation) : Prop :=
  run initial actions = .ok (final, observations)

end Silmaril.Semantics.Rust.RustBelt
