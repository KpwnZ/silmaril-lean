module

public import ZF192.Palomar.Nonhalting
public import Silmaril.Computability.BusyBeaver.Cryptids.ZF192.Thms
import all Upstream
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Computability.BusyBeaver.Cryptids.ZF192.Transport

private theorem upstream_literal_eq : PalomarZF192.machine = M192.literal := by
  have rows : PalomarZF192History.literalRows = M192.literalRows := rfl
  unfold PalomarZF192.machine M192.literal M192.tmOf
  rw [rows]

public theorem halts_iff_source_refutation :
    (∃ n, table.toMachine.FirstHalt n) ↔ CCodeSoundness.ExactProvable 1 := by
  rw [← UpstreamCheck.actual_halts_iff, upstream_literal_eq]
  exact _root_.ZF192.literal_halts_iff_refutation

public theorem nonhalting_of_named_consistent (h : PalomarZF192Theory.Consistent) :
    ¬ ∃ n, table.toMachine.FirstHalt n :=
  fun hhalts => PalomarZF192.nonhalting_of_consistent h (UpstreamCheck.actual_halts_iff.mpr hhalts)

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in [`ZF192.literal_halts_iff_refutation, `PalomarZF192.nonhalting_of_consistent,
      ``halts_iff_source_refutation, ``nonhalting_of_named_consistent] do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{name} transitively uses {axiomName}"
    logInfo m!"{name} depends on {axioms.toList}"

end Silmaril.Computability.BusyBeaver.Cryptids.ZF192.Transport
