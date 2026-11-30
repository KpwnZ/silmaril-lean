module

public import Silmaril.Machine.Lemon.Compilation.Driver.Defs
public import Silmaril.Machine.Lemon.Compilation.Validation.Thms

@[expose] public section
namespace Silmaril.Machine.Lemon.Compilation.Driver.Proofs

variable {C A K S R T V W O D : Type}
variable {spec : Spec C A K S R T V W O D} {bag : AssemblyBag} {prepare : Prepare C A S T D}

theorem runs (correct : bag.Contract spec) (driver : Invariant spec bag prepare)
    {requests before s} (initial : driver.holds requests before s) :
    ∃ trace after final, Runs spec bag prepare requests before s trace after final ∧ driver.holds [] after final := by
  induction requests generalizing before s with
  | nil => exact ⟨[], before, s, .nil, initial⟩
  | cons req rest ih =>
    obtain ⟨call, prepares, admitted⟩ := driver.entry req rest before s initial
    obtain ⟨⟨calls, final, native⟩, all⟩ := correct.method admitted
    obtain ⟨abi, result, events, middle, outcome, value, represented, observed⟩ := all calls final native
    let observation : Observation S R O := ⟨calls, events⟩
    have step : Step spec bag req before call observation middle final :=
      ⟨admitted, abi, ⟨result, native, outcome, value⟩, represented, observed⟩
    obtain ⟨trace, after, last, tail, holds⟩ :=
      ih (driver.next req rest before s call observation middle final initial prepares step)
    exact ⟨observation :: trace, after, last, .cons prepares step tail, holds⟩

end Silmaril.Machine.Lemon.Compilation.Driver.Proofs
