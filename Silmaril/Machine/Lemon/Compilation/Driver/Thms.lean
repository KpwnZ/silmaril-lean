module

public import Silmaril.Machine.Lemon.Compilation.Driver.Defs
import Silmaril.Proofs.Machine.Lemon.Compilation.Driver

namespace Silmaril.Machine.Lemon.Compilation.Driver

/-- Re-establish the caller invariant at every real return. In particular,
instantiate requests with pushRequests for explicit tokens followed by EOF. -/
public theorem runs {C A K S R T V W O D : Type}
    {spec : Spec C A K S R T V W O D} {bag : AssemblyBag} {prepare : Prepare C A S T D}
    (correct : bag.Contract spec) (driver : Invariant spec bag prepare)
    {requests before s} (initial : driver.holds requests before s) :
    ∃ trace after final, Runs spec bag prepare requests before s trace after final ∧
      driver.holds [] after final :=
  Proofs.runs correct driver initial

end Silmaril.Machine.Lemon.Compilation.Driver
