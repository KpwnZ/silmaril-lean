module

public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Defs
public import Silmaril.Semantics.Elgot.Defs

public section

namespace Silmaril.Isotope.LambdaSSA.Semantics.Erasure

open Silmaril.Elgot (Embedding Iterate)
open Interaction (Transfer splitTransfer)

universe u v w z

variable {M : Type u → Type v} {N : Type u → Type w} [Monad M] [Monad N] [Iterate M] [Iterate N]
  {A : Type u} {Φ : Type z}

private theorem term_embedding (e : Embedding M N) (bad : M (Value A)) (raw : Primitive M Φ A)
    (env : Env A) (t : Tm Φ) :
    e.map (term bad raw env t) = term (e.map bad) (fun op x => e.map (raw op x)) env t := by
  induction t generalizing env with
  | var i => exact e.map_pure _
  | unit => exact e.map_pure _
  | op op t ih => simp only [term, e.map_bind, ih]
  | pair x y ihx ihy => simp only [term, e.map_bind, ihx, ihy, e.map_pure]
  | inl x ih | inr x ih => simp only [term, e.map_bind, ih, e.map_pure]
  | let₁ a b ha hb => simp only [term, e.map_bind, ha, hb]
  | let₂ a b ha hb =>
    simp only [term, e.map_bind, ha]
    apply bind_congr
    intro p
    cases p <;> first | exact hb _ | rfl
  | case a l r ha hl hr =>
    simp only [term, e.map_bind, ha]
    apply bind_congr
    intro p
    cases p <;> first | exact hl _ | exact hr _ | rfl
  | abort a ha => simp only [term, e.map_bind, ha]

theorem region_embedding_proof (e : Embedding M N) (badTerm : M (Value A)) (badRegion : M (Transfer A))
    (raw : Primitive M Φ A) (env : Env A) (r : Region Φ) :
    e.map (region badTerm badRegion raw env r) =
      region (e.map badTerm) (e.map badRegion) (fun op x => e.map (raw op x)) env r := by
  induction r generalizing env with
  | br i a => simp only [region, e.map_bind, term_embedding, e.map_pure]
  | let₁ a b hb => simp only [region, e.map_bind, term_embedding, hb]
  | let₂ a b hb =>
    simp only [region, e.map_bind, term_embedding]
    apply bind_congr
    intro p
    cases p <;> first | exact hb _ | rfl
  | case a l r hl hr =>
    simp only [region, e.map_bind, term_embedding]
    apply bind_congr
    intro p
    cases p <;> first | exact hl _ | exact hr _ | rfl
  | cfg entry arity rows hentry hrows =>
    simp only [region, e.map_bind, hentry]
    apply bind_congr
    intro x
    cases splitTransfer arity x with
    | inl out => exact e.map_pure out
    | inr state =>
      rw [Sum.elim_inr, Sum.elim_inr, e.map_iter]
      simp only [e.map_bind, hrows, e.map_pure]

end Silmaril.Isotope.LambdaSSA.Semantics.Erasure
