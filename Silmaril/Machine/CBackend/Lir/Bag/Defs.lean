module

public import Silmaril.Machine.CBackend.Lir.Semantics.Defs
public import Silmaril.Semantics.FunctionBag.Defs

/-! Function bags over the existing Lir, linked to concrete provider bodies. -/
@[expose] public section
namespace Silmaril.Machine.Lir

structure Bag (Method R : Type) where
  functions : List (FuncId × Func R)
  entry : Method → Option FuncId

variable {Method R Hook : Type}

/-- Use the existing function inventory when Lir function numbers have been
assigned to its bodies. Installation below checks those numbers and bodies
against the actual program. -/
def Bag.ofInventory {ABI Effect Residual : Type} {shape : Silmaril.Semantics.FunctionBag.Shape ABI Effect}
    (inventory : Silmaril.Semantics.FunctionBag.Bag shape (FuncId × Func R) Residual)
    (entry : Method → Option FuncId) : Bag Method R :=
  ⟨shape.members.attach.map inventory.body, entry⟩

def Bag.Owns (bag : Bag Method R) (f : FuncId) : Prop :=
  ∃ body, (f, body) ∈ bag.functions

structure Installation (R : Type) where
  program : Prog R
  /-- A provider can include private helpers. The index is its entry function. -/
  provider : FuncId → List FuncId

def Bag.Installed (bag : Bag Method R) (link : Installation R) : Prop :=
  (bag.functions.map Prod.fst).Nodup ∧
  (∀ f body, (f, body) ∈ bag.functions → link.program.func? f = some body) ∧
  ∀ method f, bag.entry method = some f → bag.Owns f

def Bag.Imports (bag : Bag Method R) (link : Installation R) (watch : FuncId → Option Hook) : Prop :=
  ∀ f hook, watch f = some hook → f ∈ link.provider f ∧
    ∀ g ∈ link.provider f, ¬ bag.Owns g ∧ (link.program.func? g).isSome ∧
      ((watch g).isSome → g = f)

/-- A call receipt read from the actual direct call and its return. -/
structure Receipt (Hook : Type) where
  hook : Hook
  target : FuncId
  args : List Word
  values : List Word
  before : Memory
  after : Memory

variable [DecidableEq R]

/-- A finite Lir return with the provider boundaries retained in execution order.
All internal calls use Lir's actual activation stack. Provider bodies execute in
their own functions and return to the actual suspended call. -/
inductive Bag.Run (bag : Bag Method R) (link : Installation R) (watch : FuncId → Option Hook) :
    State R → List (Receipt Hook) → List Word → Memory → Prop where
  | ret {s values mem} (localCode : bag.Owns s.point.func)
      (step : step link.program s = .returned values mem) :
      bag.Run link watch s [] values mem
  | next {s t calls values mem} (localCode : bag.Owns s.point.func)
      (step : Step link.program s t) (inside : bag.Owns t.point.func)
      (rest : bag.Run link watch t calls values mem) :
      bag.Run link watch s calls values mem
  | invoke {s entry last resume f hook args results vals locs outs calls values mem}
      (localCode : bag.Owns s.point.func) (watched : watch f = some hook)
      (site : link.program.fetch s.point = some (.instr (.call f args results)))
      (inputs : s.frame.readAll args = some vals)
      (enters : Step link.program s entry) (target : entry.point.func = f)
      (body : Relation.ReflTransGen
        (fun u v => u.point.func ∈ link.provider f ∧ v.point.func ∈ link.provider f ∧
          (∀ g args results, link.program.fetch u.point = some (.instr (.call g args results)) →
            watch g = none) ∧ Step link.program u v) entry last)
      (exitSite : link.program.fetch last.point = some (.term (.ret locs)))
      (outputs : last.frame.readAll locs = some outs)
      (returns : Step link.program last resume)
      (resumes : resume.point = s.point.next ∧ resume.stack = s.stack ∧
        last.stack = ⟨s.point, s.frame⟩ :: s.stack)
      (rest : bag.Run link watch resume calls values mem) :
      bag.Run link watch s (⟨hook, f, vals, outs, entry.mem, resume.mem⟩ :: calls) values mem

/-- Entry coverage, a finite Lir return, and the postcondition for every
routed return, including its actual provider calls. -/
def Bag.MethodContract (bag : Bag Method R) (link : Installation R) (watch : FuncId → Option Hook)
    (f : FuncId) (args : List Word) (mem : Memory)
    (post : List (Receipt Hook) → List Word → Memory → Prop) : Prop :=
  ∃ start, link.program.start f args mem = some start ∧
    (∃ calls values final, bag.Run link watch start calls values final) ∧
    ∀ calls values final, bag.Run link watch start calls values final → post calls values final

end Silmaril.Machine.Lir
