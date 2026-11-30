module

public import Silmaril.Computability.UniformHaltingClock.PolynomialTally.Defs
public import Silmaril.Computability.UniformHaltingClock.Thms
import Silmaril.Computability.MeasuredFamily.Thms
import Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally.Majorant
import Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally.Realization

public section

namespace Silmaril.Computability.UniformHaltingClock.PolynomialTally

/-- Preparation restores the initial source configuration and constructs the
exact unary fuel for any positive coefficient and any natural degree. -/
theorem prepares (source : Program) (encoding : InputEncoding) (clock : PolynomialClock) :
    (setup source clock.coefficient clock.degree).Prepares encoding (ClockKind.polynomial.budget clock)
      (fun size => preparationBound clock.degree size (ClockKind.polynomial.budget clock size)) :=
  Proofs.Computability.UniformHaltingClock.PolynomialTally.prepares source encoding clock

private def overhead (clock : PolynomialClock) : PolynomialClock := ⟨6 * clock.degree + 13, by omega, 1⟩

private theorem totalBound (clock : PolynomialClock) (size : Nat) :
    preparationBound clock.degree size (ClockKind.polynomial.budget clock size) +
      (ClockKind.polynomial.budget clock size + 1) ≤
    (overhead clock).budget (size + ClockKind.polynomial.budget clock size) := by
  let fuel := ClockKind.polynomial.budget clock size
  have extra : fuel + 1 ≤ size + fuel + 1 := by omega
  have oneMore := Nat.add_le_add_left extra ((6 * clock.degree + 12) * (size + fuel + 1))
  simpa only [preparationBound, overhead, PolynomialClock.budget, Nat.pow_one,
    show 6 * clock.degree + 13 = 6 * clock.degree + 12 + 1 from rfl, Nat.add_mul, Nat.one_mul] using oneMore

/-- A concrete compiler for every polynomial clock of the selected encoding. -/
def compiler (encoding : InputEncoding) : ClockCompiler .polynomial encoding :=
  fun source clock =>
    (setup source clock.coefficient clock.degree).clockedSimulation encoding .polynomial clock
      (overhead clock) _ (prepares source encoding clock) (totalBound clock)

/-- Every natural-coefficient polynomial evaluation is bounded by one clock. -/
theorem polynomial_majorant (p : Polynomial Nat) : ∃ clock : PolynomialClock, ∀ n, p.eval n ≤ clock.budget n :=
  Proofs.Computability.UniformHaltingClock.PolynomialTally.majorant p

/-- For the fixed finite TM2 model on canonical Nat inputs, polynomial
accepting clocks and total polynomial-time deciders are equivalent. -/
theorem hasPolynomialClock_iff_hasPolynomialDecider (encoding : InputEncoding) (language : Nat → Prop) :
    HasClockedRecognizer .polynomial encoding language ↔ HasTimeDecider .polynomial encoding language :=
  hasClockedRecognizer_iff_hasTimeDecider (compiler encoding)

/-- A bound expressed directly as a natural-coefficient polynomial also
suffices, since one compiled clock majorizes it at every input size. -/
theorem hasPolynomialDecider_of_polynomial_bound {source : Program} {encoding : InputEncoding}
    {language : Nat → Prop} (p : Polynomial Nat)
    (recognizes : (inputFamily encoding language).Recognizes (source.machine encoding).haltCost)
    (bound : (inputFamily encoding language).BoundedBy (source.machine encoding).haltCost p.eval) :
    HasTimeDecider .polynomial encoding language :=
  let ⟨clock, le⟩ := polynomial_majorant p
  hasTimeDecider_of_clockedSimulation (compiler encoding source clock) recognizes (bound.mono le)

end Silmaril.Computability.UniformHaltingClock.PolynomialTally
