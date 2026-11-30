module

public import Silmaril.Computability.BusyBeaver.Cryptids.Defs
public import Silmaril.Computability.BusyBeaver.Cryptids.Published.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Cryptids.Observations

public section

namespace Silmaril.Computability.BusyBeaver.Cryptids

/-- The two execution views agree up to filtering the first move into the terminal state.
This applies to every working configuration of the ZF192 literal. -/
theorem IndexedTable.step_eq_filter_physical {states symbols : Nat} [Inhabited (Fin symbols)]
    (table : IndexedTable states symbols) (c : Config (Fin states) (Fin symbols)) :
    (table.toMachine.step c).map NamedTable.workingConfig =
      (table.toPhysicalMachine.step (NamedTable.workingConfig c)).filter
        (fun next => next.state.isSome) :=
  Proofs.step_eq_filter_physical table c

/-- The exact ZF192 table has the same working steps in both execution views. -/
theorem zf192_step_eq_filter_physical (c : Config (Fin 192) (Fin 2)) :
    zf192.map (fun table => (table.toMachine.step c).map NamedTable.workingConfig) =
      zf192.map (fun table =>
        (table.toPhysicalMachine.step (NamedTable.workingConfig c)).filter
          (fun next => next.state.isSome)) := by
  congr 1
  exact funext fun table => table.step_eq_filter_physical c

/-- An entry into a beep state is observed on exit by the native API one attempt later. -/
theorem beepOnEntry_succ {Q Γ : Type} [Inhabited Γ] [DecidableEq Q]
    (m : BeepingMachine Q Γ) (start : Config Q Γ) (n : Nat) :
    beepOnEntry m start (n + 1) = m.beepAtFrom start (n + 2) :=
  rfl

/-- The wiki's state-entry and the source's state-exit conventions on the exact
Collatz table agree after shifting positive event times by one. -/
theorem collatz_entry_exit (n : Nat) :
    collatzBeeper.map (fun ⟨_, m⟩ => beepOnEntry m Machine.initial (n + 1)) =
    collatzBeeper.map (fun ⟨_, m⟩ => m.beepAt (n + 2)) :=
  rfl

/-- Entry and exit give the same eventual-silence classification. -/
theorem eventuallySilent_iff_entry {Q Γ : Type} [Inhabited Γ] [DecidableEq Q]
    (m : BeepingMachine Q Γ) (start : Config Q Γ) :
    (∃ cutoff, ∀ t > cutoff, beepOnEntry m start t = false) ↔
      (∃ cutoff, ∀ t > cutoff, m.beepAtFrom start t = false) :=
  Proofs.eventuallySilent_iff_entry m start

end Silmaril.Computability.BusyBeaver.Cryptids
