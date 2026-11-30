module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Defs
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Correctness
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Effectiveness.TermCode

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

open Cslib.LambdaCalculus.LocallyNameless

/-- Scope at depth zero agrees with CSLib local closure on translated BLC terms. -/
theorem locallyClosed_iff_closed (term : Term) :
    term.toLocallyNameless.LC ↔ Closed term :=
  Proofs.lc_embed term

/-- Full β-normal-form reachability agrees with CSLib's leftmost normalization
on exactly decoded closed words. -/
theorem halts_iff_leftmost {word : List Bool} :
    Halts word ↔ ∃ term normal, decode word = some term ∧ Closed term ∧
      Relation.ReflTransGen Untyped.Term.Leftmost term.toLocallyNameless normal ∧
      normal.BetaNormal :=
  Proofs.halts_iff_leftmost

/-- The Boolean certificate check is primitive recursive in the word and certificate index. -/
theorem primrec_checkCertificate : Primrec₂ checkCertificate :=
  Proofs.primrec_checkCertificate

/-- Every accepted certificate proves closed-word full normalization. -/
theorem checkCertificate_sound {word : List Bool} {index : Nat}
    (h : checkCertificate word index = true) : Halts word :=
  Proofs.checkCertificate_sound h

/-- Every halting word has an accepted certificate. -/
theorem checkCertificate_complete {word : List Bool} (h : Halts word) :
    ∃ index, checkCertificate word index = true :=
  Proofs.checkCertificate_complete h

end Silmaril.Calculi.BusyBeaver.BinaryLambda
