module

public import Silmaril.Semantics.FunctionBag.Spec.Defs
import Silmaril.Semantics.FunctionBag.Thms

public section

namespace Silmaril.Proofs.Semantics.FunctionBag.Spec

open Silmaril.Semantics.FunctionBag
open Silmaril.Semantics.FunctionBag.Spec

variable {ABI Effect Contract State Place : Type}

theorem names_unique (s : Shape ABI Effect) (publish : String → Bool)
    (contract : Export ABI Effect → Contract) (valid : s.Valid) :
    ((view s publish contract).exports.map (·.name)).Nodup ∧
      ((view s publish contract).obligations.map (·.name)).Nodup := by
  constructor
  · have selected : (ambient s publish).Sublist s.exports :=
      List.filter_sublist.trans List.filter_sublist
    simpa only [view, List.map_map, Function.comp_def] using
      (selected.map (·.cut.name)).nodup valid.2.2.1
  · simpa only [view, List.map_map, Function.comp_def, obligation] using valid.2.1

theorem returns_iff {s : Shape ABI Effect} {publish : String → Bool} {step : Step State Effect}
    {contract : Export ABI Effect → Contract} {observe : Observation Contract State Effect}
    (agrees : Agrees s publish step contract observe)
    (name : String) (before : State) (trace : List Effect) (after : State) :
    (view s publish contract).returns observe name before trace after ↔
      ∃ port ∈ ambient s publish, port.cut.name = name ∧
        Run (Step.Within s step) port.cut.target before trace none after := by
  simp only [View.returns, view, List.mem_map]
  constructor
  · rintro ⟨_, ⟨port, listed, rfl⟩, named, observed⟩
    exact ⟨port, listed, named, (agrees port listed before trace after).mpr observed⟩
  · rintro ⟨port, listed, named, run⟩
    exact ⟨_, ⟨port, listed, rfl⟩, named, (agrees port listed before trace after).mp run⟩

theorem linked_obligation_iff [DecidableEq ABI] [DecidableEq Effect]
    {s : Shape ABI Effect} {policy : LinkPolicy ABI Effect Place} (witness : LinkWitness s policy)
    (publish : String → Bool) (contract : Export ABI Effect → Contract) (row : Obligation ABI Effect) :
    row ∈ (view witness.flatten publish contract).obligations ↔
      ∃ port ∈ s.imports, witness.resolve port.cut.name = none ∧ obligation port = row := by
  change row ∈ witness.remaining.map obligation ↔ _
  simp only [List.mem_map, LinkWitness.remaining_iff, and_assoc]

end Silmaril.Proofs.Semantics.FunctionBag.Spec
