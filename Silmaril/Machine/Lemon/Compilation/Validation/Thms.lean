module

public import Silmaril.Machine.Lemon.Compilation.Validation.Defs
import Silmaril.Proofs.Machine.Lemon.Compilation.Validation

namespace Silmaril.Machine.Lemon.Compilation

variable {C A K S R T V W O D L : Type}
variable {spec : Spec C A K S R T V W O D} {native : AssemblyBag}

public theorem AssemblyBag.Run.toNative {watch b exit s calls final}
    (run : native.Run watch b exit s calls final)
    (provider : ∀ address hook transfer, watch address = some (hook, transfer) →
      Silmaril.Machine.Link.Contract.Extends (native.providers address) b.code) :
    Native.Run watch b exit s calls final :=
  Proofs.nativeRun run provider

/-- One public method call has the finite return, ABI, event trace and
ownership postcondition of the shared grammar lifecycle. -/
public theorem AssemblyBag.Contract.method (h : native.Contract spec) {req state frame s exit address}
    (entry : native.Admitted spec req state frame s exit address) :
    Native.Total (spec.bounds req state frame s) (spec.watch req) exit s (spec.outcomeAt frame req state s) :=
  Proofs.method h entry

/-- The scoped bag contract supplies both conjuncts of Native.Total at every
legacy ABI entry, with the same lifecycle outcome. -/
public theorem AssemblyBag.Contract.toValidCompilation (h : native.Contract spec) :
    ValidCompilation spec native.image :=
  Proofs.validCompilation h

/-- Prove the grammar/action contract once for the canonical Lir definitions.
Each new co-installed assembly bag supplies its own semantic witness. -/
public theorem Validation.sound [DecidableEq L] {bag inst rep}
    (witness : Validation spec native (L := L) bag inst rep)
    (correct : IR.BagContract spec.grammar rep bag inst) : native.Contract spec :=
  Proofs.validated correct witness

end Silmaril.Machine.Lemon.Compilation
