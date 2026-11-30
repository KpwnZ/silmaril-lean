module

public import Silmaril.Computability.BusyBeaver.Cryptids.Defs
public import Silmaril.Computability.BusyBeaver.Cryptids.Indexed.Defs

public section

namespace Silmaril.Computability.BusyBeaver.Cryptids.Proofs

theorem step_eq_filter_physical {states symbols : Nat} [Inhabited (Fin symbols)]
    (table : IndexedTable states symbols) (c : Config (Fin states) (Fin symbols)) :
    (table.toMachine.step c).map NamedTable.workingConfig =
      (table.toPhysicalMachine.step (NamedTable.workingConfig c)).filter
        (fun next => next.state.isSome) := by
  simp only [Machine.step, IndexedTable.toMachine, IndexedTable.toPhysicalMachine,
    NamedTable.workingConfig]
  generalize (table.rows.get c.state).get c.tape.head = cell
  cases cell with
  | none => rfl
  | some cell =>
    obtain ⟨write, move, target⟩ := cell
    cases target <;> rfl

theorem eventuallySilent_iff_entry {Q Γ : Type} [Inhabited Γ] [DecidableEq Q]
    (m : BeepingMachine Q Γ) (start : Config Q Γ) :
    (∃ cutoff, ∀ t > cutoff, beepOnEntry m start t = false) ↔
      (∃ cutoff, ∀ t > cutoff, m.beepAtFrom start t = false) := by
  constructor
  · rintro ⟨cutoff, quiet⟩
    refine ⟨cutoff + 1, ?_⟩
    intro t ht
    have ⟨n, h⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
    subst t
    exact quiet (n + 1) (by omega)
  · rintro ⟨cutoff, quiet⟩
    refine ⟨cutoff, ?_⟩
    intro t ht
    cases t with
    | zero => rfl
    | succ n => exact quiet (n + 2) (by omega)

end Silmaril.Computability.BusyBeaver.Cryptids.Proofs
