module

public import Silmaril.Computability.BusyBeaver.Uniform.TM0.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Uniform.PostTuring

public section

namespace Silmaril.Computability.BusyBeaver.TableCode

/-- Extracting a supported TM0 table and installing its input preserves halting. -/
theorem TM0Body.withInput_halts {A L : Type} [Inhabited A] [Inhabited L]
    [DecidableEq A] [DecidableEq L] (m : Turing.TM0.Machine A L) (labels : List L) (symbols : List A)
    (closed : Turing.TM0.Supports m {l | l ∈ labels}) (complete : ∀ a, a ∈ default :: symbols)
    (xs : List A) :
    ((TM0Body.ofLists m labels symbols).withInput xs).Halts ↔ (Turing.TM0.eval m xs).Dom :=
  Proofs.tm0Body_withInput_halts m labels symbols closed complete xs

end Silmaril.Computability.BusyBeaver.TableCode
