module

public import Silmaril.Semantics.FunctionBag.Algebra.Defs

/-! A named view of an existing FunctionBag cut. The underlying bag owns the
bodies, dispatch, residuals and site-scoped ingress. -/

@[expose] public section

namespace Silmaril.Semantics.FunctionBag.Spec

variable {ABI Effect Contract State : Type}

structure PublicContract (ABI Effect Contract : Type) where
  name : String
  symbol : String
  abi : ABI
  effects : List Effect
  contract : Contract

structure Obligation (ABI Effect : Type) where
  name : String
  symbol : String
  abi : ABI
  effects : List Effect
  deriving DecidableEq

structure View (ABI Effect Contract : Type) where
  exports : List (PublicContract ABI Effect Contract)
  obligations : List (Obligation ABI Effect)

/-- Publish selected ambient ports by API name. Ingress belongs to the cut
used for binding, so it cannot be published by this selector. -/
def ambient (s : Shape ABI Effect) (publish : String → Bool) : List (Export ABI Effect) :=
  (s.restrictAPI (publish ∘ (·.cut.name))).exports.filter (·.cut.fromSite.isNone)

def obligation (port : Import ABI Effect) : Obligation ABI Effect :=
  ⟨port.cut.name, port.symbol, port.abi, port.effects⟩

def view (s : Shape ABI Effect) (publish : String → Bool)
    (contract : Export ABI Effect → Contract) : View ABI Effect Contract where
  exports := (ambient s publish).map fun port =>
    ⟨port.cut.name, port.symbol, port.abi, port.effects, contract port⟩
  obligations := s.imports.map obligation

abbrev Observation (Contract State Effect : Type) := Contract → State → List Effect → State → Prop

/-- A successful return projected by the supplied contract interpretation. -/
def View.returns (api : View ABI Effect Contract) (observe : Observation Contract State Effect)
    (name : String) (before : State) (trace : List Effect) (after : State) : Prop :=
  ∃ row ∈ api.exports, row.name = name ∧ observe row.contract before trace after

/-- The application supplies ABI and observation agreement for each published
entry. For linked bags the step can be the placed witness's wired step. -/
def Agrees (s : Shape ABI Effect) (publish : String → Bool) (step : Step State Effect)
    (contract : Export ABI Effect → Contract) (observe : Observation Contract State Effect) : Prop :=
  ∀ port ∈ ambient s publish, ∀ before trace after,
    Run (Step.Within s step) port.cut.target before trace none after ↔
      observe (contract port) before trace after

end Silmaril.Semantics.FunctionBag.Spec
