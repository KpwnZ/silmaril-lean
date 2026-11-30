module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.Composite.Packed.Product.Flat.BitEntry.Tags.Grammar.OrderedExits.RetainedBit.FiniteTrees.Silent.Cycles.Normalize.Pending.Unit.WeakTree.Source.Institution.Defs

/-! # One-register LambdaRTL with ordered Bit exits -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.RetainedBitRTL

open Silmaril.SSA.LambdaRTL (CFG)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles (Table)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees (Program Transfer)
open Silmaril.Elgot.ITree (Tree diverge HasTrace)
open Silmaril.Logic.ITree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check (Witness)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement (sourceIncluded sourceCounterexample)
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll
  (Runtime Result encodeBit)

abbrev Label (K m : Nat) := Fin (K+1) ⊕ Fin m
abbrev Graph (K m : Nat) := CFG Unit (Label K m) Bool

/-- Pure forwarding preserves the register. A request reads it, then the
reply tag chooses a branch and the reply payload overwrites the register. -/
inductive Row (K m : Nat)
  | jump (target : Label K m)
  | ask (opcode : Bool) (left right : Label K m)
  deriving DecidableEq

structure TableRTL (K m : Nat) where
  start : Fin (K+1)
  row : Fin (K+1) → Row K m

variable {K L m : Nat}

def Row.body : Row K m → CFG.Body Unit (Label K m) Bool
  | .jump j => .term (.br j (.var ()))
  | .ask op l r => .term (.case (.app op (.var ())) () (.br l (.var ())) () (.br r (.var ())))

/-- The exact mutable CFG uses the same register as block parameter, query
operand, case binder and branch argument. Its only missing labels are exits. -/
def TableRTL.written (t : TableRTL K m) : Graph K m where
  entry := (Row.jump (.inl t.start)).body
  blocks := (List.finRange (K+1)).map fun i => (.inl i, ⟨(), (t.row i).body⟩)

def Row.read : CFG.Body Unit (Label K m) Bool → Option (Row K m)
  | .term (.br j (.var ())) => some (.jump j)
  | .term (.case (.app op (.var ())) () (.br l (.var ())) () (.br r (.var ()))) => some (.ask op l r)
  | _ => none

/-- Admit exact positional graphs, including their written start and block
order. The final equality checks that every decoded row is the literal row. -/
def admit? (g : Graph K m) : Option (TableRTL K m) :=
  match Row.read g.entry with
  | some (.jump (.inl start)) =>
    let t : TableRTL K m := ⟨start, fun i =>
      ((g.blocks.lookup (.inl i)).bind fun b => Row.read b.body).getD (.jump (.inl i))⟩
    if t.written = g then some t else none
  | _ => none

/-- Local headers keep their order. Each outward address has a pure return
relay, matching the missing-label step of the mutable runner. -/
def position : Label K m ≃ Fin (K+m+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

def Row.lower : Row K m → Program (K+m) m 0
  | .jump j => .stop (fun h => .jump (position j) (h 0))
  | .ask op l r => .ask op (fun h => h 0)
      (.stop fun h => .jump (position l) (h 0))
      (.stop fun h => .jump (position r) (h 0))

def TableRTL.lower (t : TableRTL K m) : Table (K+m) m where
  start := position (.inl t.start)
  program i := match position.symm i with
    | .inl j => (t.row j).lower
    | .inr e => .stop (fun h => .exit e (h 0))

/-- Both runners use the existing typed request interpretation. Pure shape
checks share the SSA tagged values. -/
def model : Silmaril.SSA.LambdaRTL.Model Bool (Tree Events) Runtime where
  unit := .unit
  pair := .pair
  inl := .inl
  inr := .inr
  unpair
    | .pair a b => pure (a, b)
    | _ => diverge
  split
    | .inl a => pure (.inl a)
    | .inr b => pure (.inr b)
    | _ => diverge
  app op := interpretation.raw (.ask op)
  abort _ := diverge

/-- Observe the native mutable run at its written entry and initialize the
single register with the public Bit. An internal label cannot return in an
admitted graph. The outward result retains its exact ordinal and argument. -/
noncomputable def run (g : Graph K m) (b : Bool) : Tree Events Result := do
  let (label, payload, _) ← CFG.Cyclic.run model g (fun _ => encodeBit (bit b))
  match label with
  | .inl _ => diverge
  | .inr e => pure (e.val, payload)

/-- Compare two admitted mutable CFGs with the retained-Bit worklist. -/
def TableRTL.check (t : TableRTL K m) (u : TableRTL L m) : Bool :=
  sourceIncluded t.lower u.lower

def TableRTL.counterexample (t : TableRTL K m) (u : TableRTL L m) : Option (Witness m) :=
  sourceCounterexample t.lower u.lower

/-- Failure to admit either original CFG yields no comparison. -/
def compare? (g : Graph K m) (h : Graph L m) : Option Bool := do
  let t ← admit? g
  let u ← admit? h
  pure (t.check u)

/-- The shared handled-trace sentence uses the two native RTL runs. -/
noncomputable def translate (g : Graph K m) (h : Graph L m) (b : Bool) :
    TraceInstitution.Sentence.{0,0} Source.Handled.signature :=
  ⟨Result, run g b, HasTrace (run h b)⟩

end Silmaril.Isotope.Bridge.RetainedBitRTL
