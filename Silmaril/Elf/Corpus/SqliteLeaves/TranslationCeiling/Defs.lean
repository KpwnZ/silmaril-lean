module

public import Silmaril.Elf.Corpus.SqliteLeaves.Defs
public import Silmaril.Semantics.TranslationCeiling.Defs

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling

open Silmaril.X86 (MState Word)
open Silmaril.X86.Ext (Loaded Returns)
open Silmaril.Semantics.TranslationCeiling (ObservationRefines)

/-- A proposed source IR body and named contract for the rounding function.
Both are compared against one target function object. -/
structure RoundupSource where
  expr : RoundupExpr
  request : RuleRequest

/-- The complete decoded body projects to the proposed register expression. -/
def bodyMatch : SetRel RoundupSource FunctionObject :=
  {p | liftRoundup p.2 = some p.1.expr}

/-- The existing checker accepts the proposed contract for this function object.
This also enforces its ABI, relocation and approved byte-template checks. -/
def contractMatch : SetRel RoundupSource FunctionObject :=
  {p | check p.2 p.1.request = some .memRoundup}

instance (s : RoundupSource) (f : FunctionObject) : Decidable ((s, f) ∈ bodyMatch) :=
  inferInstanceAs (Decidable (liftRoundup f = some s.expr))

instance (s : RoundupSource) (f : FunctionObject) : Decidable ((s, f) ∈ contractMatch) :=
  inferInstanceAs (Decidable (check f s.request = some .memRoundup))

structure Call where
  state : MState
  exit : Word

/-- Relate the source's input scenario to a loaded target at a fixed bias.
The same state supplies the low 32 bits of RDI and the SysV return slot. -/
def Ready (bias : Word) (f : FunctionObject) (call : Call) : Prop :=
  Loaded call.state.memory (f.entry bias) f.body ∧
    call.state.core.rip = f.entry bias ∧ CallReady call.state call.exit

/-- The artifact admits at least one call at the selected bias. -/
def callProfile (bias : Word) : SetRel RoundupSource FunctionObject :=
  {p | ∃ call, Ready bias p.2 call}

def sourceReturns (s : RoundupSource) (call : Call) : Set (BitVec 32) :=
  {s.expr.eval ((call.state.core.read .rdi).setWidth 32)}

/-- Project a returning x86 execution to EAX. The artifact determines the entry
and loaded code through `Ready`. -/
def machineReturns (_ : FunctionObject) (call : Call) : Set (BitVec 32) :=
  {v | ∃ final, Returns call.exit call.state final ∧ (final.core.read .rax).setWidth 32 = v}

/-- For each admitted call, the source's return value has a matching finite
machine return to the supplied exit. -/
def returnCeiling (bias : Word) : SetRel RoundupSource FunctionObject :=
  ObservationRefines (fun _ f => Ready bias f) sourceReturns machineReturns

end Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling
