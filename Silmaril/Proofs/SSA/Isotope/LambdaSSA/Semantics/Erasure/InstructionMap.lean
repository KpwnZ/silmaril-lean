module

public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Erasure

open Silmaril.Isotope Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Erasure
open Silmaril.Isotope.LambdaSSA.Semantics.Interaction (Transfer BlockInput splitTransfer)
open Silmaril.Elgot (Iterate)

universe u v w z

variable {M : Type u → Type w} [Monad M] {Φ : Type v} {Ψ : Type z} {A : Type u}

private theorem term_mapInstr (f : Φ → Ψ) (raw : Primitive M Ψ A) (bad : M (Value A))
    (env : Env A) (a : Tm Φ) :
    term bad raw env (a.mapInstr f) = term bad (raw ∘ f) env a := by
  induction a generalizing env <;> simp [Tm.mapInstr, term, Function.comp_apply, *]

theorem region_mapInstr [Iterate M] (f : Φ → Ψ) (raw : Primitive M Ψ A)
    (badTerm : M (Value A)) (badRegion : M (Transfer A)) (env : Env A) (r : Region Φ) :
    region badTerm badRegion raw env (r.mapInstr f) =
      region badTerm badRegion (raw ∘ f) env r := by
  induction r generalizing env with
  | cfg entry arity blocks ihEntry ihBlocks =>
    simp only [Region.mapInstr, region, ihEntry]
    have step :
        (fun p : BlockInput A arity =>
          region badTerm badRegion raw (extend env p.2) ((blocks p.1).mapInstr f) >>=
            fun out => pure (splitTransfer arity out)) =
        (fun p : BlockInput A arity =>
          region badTerm badRegion (raw ∘ f) (extend env p.2) (blocks p.1) >>=
            fun out => pure (splitTransfer arity out)) := by
      funext p
      rw [ihBlocks]
    rw [step]
  | br | let₁ | let₂ | case => simp [Region.mapInstr, region, term_mapInstr, *]

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Erasure
