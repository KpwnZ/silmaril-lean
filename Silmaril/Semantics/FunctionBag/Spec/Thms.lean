module

public import Silmaril.Semantics.FunctionBag.Spec.Defs
import Silmaril.Proofs.Semantics.FunctionBag.Spec

public section

namespace Silmaril.Semantics.FunctionBag.Spec

variable {ABI Effect Contract State Place : Type}

/-- A valid cut supplies unique names within each published port inventory. -/
theorem names_unique (s : Shape ABI Effect) (publish : String → Bool)
    (contract : Export ABI Effect → Contract) (valid : s.Valid) :
    ((view s publish contract).exports.map (·.name)).Nodup ∧
      ((view s publish contract).obligations.map (·.name)).Nodup :=
  Proofs.Semantics.FunctionBag.Spec.names_unique s publish contract valid

/-- An observation of a published name agrees with the underlying bag run
under the entry policy. The run uses the complete cut, including hidden helpers. -/
theorem returns_iff {s : Shape ABI Effect} {publish : String → Bool} {step : Step State Effect}
    {contract : Export ABI Effect → Contract} {observe : Observation Contract State Effect}
    (agrees : Agrees s publish step contract observe)
    (name : String) (before : State) (trace : List Effect) (after : State) :
    (view s publish contract).returns observe name before trace after ↔
      ∃ port ∈ ambient s publish, port.cut.name = name ∧
        Run (Step.Within s step) port.cut.target before trace none after :=
  Proofs.Semantics.FunctionBag.Spec.returns_iff agrees name before trace after

/-- The placed link witness discharges exactly its resolved imports in the view. -/
theorem linked_obligation_iff [DecidableEq ABI] [DecidableEq Effect]
    {s : Shape ABI Effect} {policy : LinkPolicy ABI Effect Place} (witness : LinkWitness s policy)
    (publish : String → Bool) (contract : Export ABI Effect → Contract) (row : Obligation ABI Effect) :
    row ∈ (view witness.flatten publish contract).obligations ↔
      ∃ port ∈ s.imports, witness.resolve port.cut.name = none ∧ obligation port = row :=
  Proofs.Semantics.FunctionBag.Spec.linked_obligation_iff witness publish contract row

end Silmaril.Semantics.FunctionBag.Spec
