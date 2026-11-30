module

public import Silmaril.Machine.Lemon.Compilation.Bag.Defs

/-! Semantic evidence required of a validator for a particular installed bag. -/
@[expose] public section
namespace Silmaril.Machine.Lemon.Compilation

open Silmaril.X86 (Word)
open Silmaril.X86.Sse9 (XState)
open Native

variable {C A K S R T V W O D L : Type} [DecidableEq L]

/-- Representation and observation adequacy is independent of parser
correctness. In particular, the result relation preserves every result chunk
described by the ABI and the effect relation preserves the same ordered list. -/
structure Observations (spec : Spec C A K S R T V W O D) (rep : IR.Interface C A K S R T V W O D) where
  input : XState → Lir.Memory → Prop
  output : XState → List Word → Lir.Memory → Prop
  /-- If the native contract reads action events from instrumentation, the
  per-build proof must relate that instrumentation to the one used on the IR. -/
  effects : XState → XState → Lir.Memory → Lir.Memory → Prop
  inputRep : ∀ state s mem, input s mem → spec.represents state s → rep.represents state mem
  inputReady : ∀ req state s mem, input s mem → spec.ready req state s → rep.ready req state mem
  args : ∀ req, List.Forall₂ IR.argMatches (spec.args req) (rep.args req)
  outputRep : ∀ state s values mem, output s values mem → rep.represents state mem → spec.represents state s
  result : ∀ s values mem r, output s values mem → IR.resultMatches values r → resultAt s r
  events : ∀ req s final mem out trace, effects s final mem out →
    rep.effectsAt req mem out trace → spec.effectsAt req s final trace

/-- A witness connects one installed assembly bag to the exact definitions and
provider installation on which the canonical IR theorem is stated. -/
structure Validation (spec : Spec C A K S R T V W O D) (native : AssemblyBag)
    (bag : Lir.Bag Method L) (inst : IR.Installation C A S T D L)
    (rep : IR.Interface C A K S R T V W O D) where
  obs : Observations spec rep
  /-- The same logical provider has concrete entries at both levels. -/
  provider : Request C A S T D → Lir.FuncId → Option Word
  exports : ∀ method, (bag.entry method).isSome = (spec.entries.address method).isSome
  bindsImports : ∀ req f hook, inst.watch req f = some hook →
    ∃ address transfer, provider req f = some address ∧ spec.watch req address = some (hook, transfer)
  installed : native.Installed spec
  /-- All admitted native callers are covered. Only independently stated
  ABI, loading, ownership and representation preconditions are in Admitted. -/
  entry : ∀ req state frame s exit address, native.Admitted spec req state frame s exit address →
    ∃ mem, obs.input s mem
  /-- A returning IR execution must yield a finite, routed native run.
  A simulation of native steps that allows indefinite stuttering is insufficient. -/
  progress : ∀ req state frame s exit address f mem start calls values out,
    native.Admitted spec req state frame s exit address → bag.entry req.method = some f →
    obs.input s mem → inst.link.program.start f (rep.args req) mem = some start →
    bag.Run inst.link (inst.watch req) start calls values out →
    ∃ actual final, native.Run (spec.watch req) (spec.bounds req state frame s) exit s actual final
  /-- Each admitted native return has an actual canonical IR return. The matched
  provider receipts preserve order, binding, and all allocator observations.
  Native ABI restoration is a machine obligation. -/
  returns : ∀ req state frame s exit address f mem start actual final,
    native.Admitted spec req state frame s exit address → bag.entry req.method = some f →
    obs.input s mem → inst.link.program.start f (rep.args req) mem = some start →
    Native.Run (spec.watch req) (spec.bounds req state frame s) exit s actual final →
    returned s exit final ∧
      ∃ calls values out, bag.Run inst.link (inst.watch req) start calls values out ∧
        List.Forall₂ (fun a b => provider req a.target = some (pc b.entry) ∧
          Grammar.CallModel.Refines (IR.callModel rep.storage) callModel a b) calls actual ∧
        obs.output final values out ∧ obs.effects s final mem out

end Silmaril.Machine.Lemon.Compilation
