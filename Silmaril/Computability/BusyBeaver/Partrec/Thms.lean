module

public import Silmaril.Computability.BusyBeaver.Partrec.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Partrec.Compiler
import Silmaril.Proofs.Computability.BusyBeaver.Partrec.Numerical

public section

namespace Silmaril.Computability.BusyBeaver.PartrecCompiler

/-- On a singleton input, lowering gives the numerical result as a singleton. -/
theorem lower_eval (c : Nat.Partrec.Code) (n : Nat) :
    (lower c).eval [n] = (c.eval n).map (fun x => [x]) :=
  Source.Proofs.lower_eval c n

/-- The compiled list program halts on the blank tape exactly on the source domain. -/
theorem compileList_halts (c : Turing.ToPartrec.Code) (xs : List Nat) :
    (compileList c xs).Halts ↔ (c.eval xs).Dom :=
  Proofs.compileList_halts c xs

/-- The compiled numerical program halts on the blank tape exactly on the source domain. -/
theorem compile_halts (input : Nat.Partrec.Code × Nat) :
    (compile input).Halts ↔ (input.1.eval input.2).Dom := by
  rw [compile, compileList_halts, lower_eval]
  rfl

end Silmaril.Computability.BusyBeaver.PartrecCompiler
