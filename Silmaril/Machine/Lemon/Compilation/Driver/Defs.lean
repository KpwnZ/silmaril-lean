module

public import Silmaril.Machine.Lemon.Compilation.Bag.Defs
public import Silmaril.Formats.Lemon.Runtime.Execution.Sequence.Defs

/-! Caller-supplied sequencing of the public parser methods. -/
@[expose] public section
namespace Silmaril.Machine.Lemon.Compilation.Driver

open Silmaril.X86 (Word)
open Silmaril.X86.Sse9 (XState)
open Silmaril.Formats.Lemon.Runtime (Event TokenCall)
open Native

variable {C A K S R T V W O D : Type}

def pushRequests (base : Word) (eof : T) (extra : A) :
    List (TokenCall S T A) → List (Request C A S T D)
  | [] => [.push base (.eof eof) extra]
  | token :: tokens => .push base token.input token.extra :: pushRequests base eof extra tokens

structure Call where
  frame : Frame
  entry : XState
  exit : Word
  address : Word

/-- The caller establishes the next real ABI entry from the previous return.
This relation can include caller-owned stack setup and input lifetimes. -/
abbrev Prepare (C A S T D : Type) := XState → Request C A S T D → Call → Prop

structure Observation (S R O : Type) where
  calls : Calls
  events : List (Event S R O)

structure Step (spec : Spec C A K S R T V W O D) (bag : AssemblyBag) (req : Request C A S T D)
    (before : State C A K S V D W) (call : Call) (observation : Observation S R O)
    (after : State C A K S V D W) (final : XState) : Prop where
  admitted : bag.Admitted spec req before call.frame call.entry call.exit call.address
  abi : returned call.entry call.exit final
  result : ∃ result, Native.Run (spec.watch req) (spec.bounds req before call.frame call.entry)
    call.exit call.entry observation.calls final ∧
    Outcome spec call.frame before req result observation.calls observation.events after ∧
    resultAt final result
  represented : spec.represents after final
  observed : spec.effectsAt req call.entry final observation.events

inductive Runs (spec : Spec C A K S R T V W O D) (bag : AssemblyBag) (prepare : Prepare C A S T D) :
    List (Request C A S T D) → State C A K S V D W → XState → List (Observation S R O) →
      State C A K S V D W → XState → Prop
  | nil {state s} : Runs spec bag prepare [] state s [] state s
  | cons {req rest before previous call observation middle final trace after last}
      (prepares : prepare previous req call)
      (step : Step spec bag req before call observation middle final)
      (tail : Runs spec bag prepare rest middle final trace after last) :
      Runs spec bag prepare (req :: rest) before previous (observation :: trace) after last

/-- The invariant may depend on the requests still to be made. Each call's
actual return re-establishes it, including ownership of the next input. -/
structure Invariant (spec : Spec C A K S R T V W O D) (bag : AssemblyBag)
    (prepare : Prepare C A S T D) where
  holds : List (Request C A S T D) → State C A K S V D W → XState → Prop
  entry : ∀ req rest before s, holds (req :: rest) before s →
    ∃ call, prepare s req call ∧ bag.Admitted spec req before call.frame call.entry call.exit call.address
  next : ∀ req rest before s call observation after final, holds (req :: rest) before s →
    prepare s req call → Step spec bag req before call observation after final → holds rest after final

end Silmaril.Machine.Lemon.Compilation.Driver
