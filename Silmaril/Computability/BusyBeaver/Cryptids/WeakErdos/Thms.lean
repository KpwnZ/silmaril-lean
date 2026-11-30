module

public import Silmaril.Computability.BusyBeaver.Cryptids.WeakErdos.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Cryptids.WeakErdos

public section

namespace Silmaril.Computability.BusyBeaver.Cryptids.WeakErdos

/-- Parsing the four-state catalogue literal gives exactly the marked machine. -/
theorem marked_program : weakErdos44.program = .ok ⟨3, 3, marked⟩ := Proofs.marked_program

/-- Parsing the five-state catalogue literal gives exactly the companion machine. -/
theorem companion_program : weakErdos54.program = .ok ⟨4, 3, companion.machine⟩ :=
  Proofs.companion_program

/-- In the blank-start run, the cell immediately to the left of a marked attempt is blank. -/
theorem adjacent_blank {n : Nat} {c : Config (Fin 4) (Fin 4)}
    (run : marked.runFrom n Machine.initial = some c) (event : isMarked c = true) :
    c.tape.nth (-1) = 0 := Proofs.adjacent_blank run event

/-- An unmarked transition agrees after renaming the state and preserving the head and tape. -/
theorem ordinary_step (c : Config (Fin 4) (Fin 4)) (quiet : isMarked c = false) :
    companion.machine.step (embed c) = (marked.step c).map embed :=
  Proofs.ordinary_step c quiet

/-- On C/0 with a blank left neighbor, the companion goes left into D, returns to the
original head and tape in E, then performs the marked machine's move to B. -/
theorem detour (c : Config (Fin 4) (Fin 4)) (event : isMarked c = true)
    (leftBlank : c.tape.nth (-1) = 0) :
    companion.machine.runFrom 1 (embed c) = some ⟨3, c.head - 1, c.tape.move .left⟩ ∧
    companion.machine.runFrom 2 (embed c) = some ⟨4, c.head, c.tape⟩ ∧
    companion.machine.runFrom 3 (embed c) = (marked.step c).map embed :=
  Proofs.detour c event leftBlank

/-- The two prefixes agree at every block boundary, including the whole tape and head. -/
theorem run_at_companionTime (n : Nat) :
    companion.machine.runFrom (companionTime n) Machine.initial =
      (marked.runFrom n Machine.initial).map embed := Proofs.run_at_companionTime n

/-- Each marked-machine attempt costs between one and three companion attempts. -/
theorem companionTime_bounds (n : Nat) :
    n ≤ companionTime n ∧ companionTime n ≤ 3 * n := Proofs.companionTime_bounds n

/-- Every companion beep is the D exit on the second attempt of a marked block.
The block starts after `n` attempts in the marked machine. -/
theorem beep_iff (t : Nat) :
    companion.beepAt t = true ↔
      ∃ n, markedBeep (n + 1) = true ∧ t = companionTime n + 2 := Proofs.beep_iff t

/-- The blank-start machines agree on whether beeps occur arbitrarily late. -/
theorem infinitelyOften_iff :
    (∀ cutoff, ∃ t > cutoff, markedBeep t = true) ↔ companion.InfinitelyOften :=
  Proofs.infinitelyOften_iff

/-- The blank-start machines agree on whether they eventually stop beeping. -/
theorem eventuallySilent_iff :
    (∃ cutoff, ∀ t > cutoff, markedBeep t = false) ↔ companion.EventuallySilent :=
  Proofs.eventuallySilent_iff

end Silmaril.Computability.BusyBeaver.Cryptids.WeakErdos
