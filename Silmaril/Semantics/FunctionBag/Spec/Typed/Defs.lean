module

public import Silmaril.Semantics.FunctionBag.Spec.Defs

/-! Dependent result contracts for the named ambient exports of a FunctionBag cut. -/

@[expose] public section

namespace Silmaril.Semantics.FunctionBag.Spec

/-- The common input domain and result, independent of the implementation's
entry state and its caller obligations. -/
structure TypedContract where
  Input : Type
  Output : Type
  domain : Input → Prop
  result : Input → Output

/-- The listed roots are exactly the selected ambient ports of the cut.
Use a finite key type to give different exports different input and result types. -/
structure TypedView {ABI Effect : Type} (s : Shape ABI Effect) (publish : String → Bool)
    (Root : Type) where
  roots : List Root
  port : Root → Export ABI Effect
  covers : roots.map port = ambient s publish
  contract : Root → TypedContract

variable {ABI Effect Root : Type} {s : Shape ABI Effect} {publish : String → Bool}

def TypedView.find? (api : TypedView s publish Root) (name : String) : Option Root :=
  api.roots.find? fun root => (api.port root).cut.name == name

/-- The cut supplies the outstanding obligations, including unresolved ports. -/
def TypedView.obligations (_api : TypedView s publish Root) : List (Obligation ABI Effect) :=
  s.imports.map obligation

/-- Each implementation supplies its own caller premises, ordered trace and
return relation. The return relation can retain the final-state frame. -/
structure Implementation (spec : TypedContract) where
  Entry : Type
  Event : Type
  ready : spec.Input → Entry → Prop
  trace : spec.Input → Entry → List Event
  returns : Entry → List Event → spec.Output → Prop

def Implementation.Correct {spec : TypedContract} (body : Implementation spec) : Prop :=
  ∀ input entry, spec.domain input → body.ready input entry →
    body.returns entry (body.trace input entry) (spec.result input)

/-- A check of every selected export under its own caller premises.
Wiring, import satisfaction and execution from additional entry points belong
to the underlying FunctionBag validation. -/
def TypedView.Implements (api : TypedView s publish Root)
    (body : (root : Root) → Implementation (api.contract root)) : Prop :=
  ∀ root ∈ api.roots, (body root).Correct

end Silmaril.Semantics.FunctionBag.Spec
