module

public import Silmaril.Computability.BusyBeaver.Cryptids.ZF192.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Cryptids.ZF192.Replay

public section

namespace Silmaril.Computability.BusyBeaver.Cryptids.ZF192

/-- Rendering the indexed table recovers the entire wiki-linked text, including both
terminal actions. -/
theorem render_table : table.render 192 = zf192Source := Proofs.render_table

/-- All 384 cells, including terminal actions, match the upstream literal. -/
theorem transition_matches (q : Fin 192) (a : Fin 2) :
    (table.toPhysicalMachine.transition (some q) a).map encodeInstruction =
      BinaryTape.machine q.val (bit a) :=
  Proofs.transition_matches q a

/-- One physical step agrees with the upstream interpreter, including the tape on entry to 192. -/
theorem step_matches (c : Config (Option (Fin 192)) (Fin 2)) :
    (table.toPhysicalMachine.step c).map encode = BinaryTape.step BinaryTape.machine (encode c) :=
  Proofs.step_matches c

/-- Source row 0 on symbol 1 writes 1 and moves right before entering 192. -/
theorem terminal_right (c : Config (Fin 192) (Fin 2)) (hq : c.state = 0) (ha : c.tape.head = 1) :
    table.toPhysicalMachine.step (NamedTable.workingConfig c) =
      some ⟨none, c.head + 1, (c.tape.write 1).move .right⟩ :=
  Proofs.terminal_right c hq ha

/-- Source row 165 on symbol 0 writes 0 and moves left before entering 192. -/
theorem terminal_left (c : Config (Fin 192) (Fin 2)) (hq : c.state = 165) (ha : c.tape.head = 0) :
    table.toPhysicalMachine.step (NamedTable.workingConfig c) =
      some ⟨none, c.head - 1, (c.tape.write 0).move .left⟩ :=
  Proofs.terminal_left c hq ha

/-- Every physical prefix from every native configuration agrees with the upstream run
on its encoded configuration. The encoding preserves the head-relative tape. -/
theorem run_matches (n : Nat) (c : Config (Option (Fin 192)) (Fin 2)) :
    (table.toPhysicalMachine.runFrom n c).map encode =
      BinaryTape.run BinaryTape.machine n (encode c) :=
  Proofs.run_matches n c

/-- The blank start is state zero on an all-zero tape in both interpreters. -/
theorem encode_physicalStart : encode physicalStart = BinaryTape.zc 0 [] [] := rfl

/-- The blank-start attempted-halt run is the working projection of the physical run. -/
theorem working_run (n : Nat) :
    table.toMachine.runFrom n Machine.initial =
      (table.toPhysicalMachine.runFrom n physicalStart).bind working :=
  Proofs.working_run n

/-- The attempted-halt time equals the index of physical entry to the terminal state. -/
theorem firstHalt_iff_terminal (n : Nat) :
    table.toMachine.FirstHalt n ↔ ∃ c, table.toPhysicalMachine.runFrom n physicalStart =
      some c ∧ c.state = none :=
  Proofs.firstHalt_iff_terminal n

/-- The attempted-halt time equals the upstream run index of state 192. -/
theorem firstHalt_iff_source_terminal (n : Nat) :
    table.toMachine.FirstHalt n ↔
      ∃ c, BinaryTape.run BinaryTape.machine n (BinaryTape.zc 0 [] []) = some c ∧ c.q = 192 :=
  Proofs.firstHalt_iff_source_terminal n

/-- The physical interpreter counts the subsequent undefined attempt one step later. -/
theorem firstHalt_iff_physical_observation (n : Nat) :
    table.toMachine.FirstHalt n ↔ table.toPhysicalMachine.FirstHaltFrom physicalStart (n + 1) :=
  Proofs.firstHalt_iff_physical_observation n

/-- Upstream reachability of a configuration with no outgoing step is equivalent to
blank-start halting in the attempted-halt convention. -/
theorem halts_iff_exists_firstHalt :
    BinaryTape.Halts BinaryTape.machine (BinaryTape.zc 0 [] []) ↔
      ∃ n, table.toMachine.FirstHalt n :=
  Proofs.halts_iff_exists_firstHalt

end Silmaril.Computability.BusyBeaver.Cryptids.ZF192
