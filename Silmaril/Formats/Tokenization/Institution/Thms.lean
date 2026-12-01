module

public import Silmaril.Formats.Tokenization.Institution.Defs
public import Silmaril.Logic.Institution
import Silmaril.Proofs.Formats.Tokenization.Institution

@[expose] public section

/-!
# The tokenizer institution — theorems and functor

PROVED (standard axioms; proof of `lift_map` in
`Silmaril/Proofs/Formats/Tokenization/Institution.lean`):

* `lift_map`: `lift M.family (map σ φ) bs ↔ lift (M.family ∘ σ.rename) φ bs`, by induction on φ.
* `sat_map_iff`: **the satisfaction condition** `M ⊨ σ(φ) ↔ M|σ ⊨ φ` for every morphism `σ`,
  model `M : Model B`, sentence `φ : Sen A`; follows from `lift_map` in three lines.
* `Sen.map_id`, `Sen.map_comp`: sentence translation is functorial; both are one-line
  `List.map` lemmas.
* `inst : Sig ⥤ Room.{0, 1, 1}`: **the tokenizer institution** as a functor into rooms.
* `classic`: same in direct (Goguen–Burstall) form.
* `tokenizerER`: the semantic entailment relation of the tokenizer room satisfies all Tarski
  laws (reflexivity, monotonicity, transitivity) — it is the entailment component of the
  tokenizer pi-institution.
* `entails_map`: **translation inclusion** — corridors translate semantic consequence forward.
  Equality would require model-expansiveness of the corridor; it fails for non-surjective
  renamings (e.g. collapsing two token kinds to one). The forward direction is a consequence
  of `Corridor.entails_map` applied to the tokenizer corridor.
* `tokenizerEntailmentSys`: the pi-institution entailment system `Sig ⥤ ER`.

## Pi-institution notes

A *pi-institution* (Fiadeiro–Sernadas / Mossakowski–Diaconescu–Tarlecki) is an institution
equipped with an entailment system (a functor `Sign ⥤ ER`). For the tokenizer institution the
entailment system is the semantic one: `tokenizerEntailmentSys = inst ⋙ Room.semanticFunctor`.
The Tarski laws are inherited from `Room.semanticER`, not proved separately.

Translation inclusion (`entails_map`) states: if `σ : A ⟶ B` is a token renaming and
`Γ ⊨_A φ`, then `σ(Γ) ⊨_B σ(φ)`. Equality (`Γ ⊨_A φ ↔ σ(Γ) ⊨_B σ(φ)`) holds iff
`corridor σ` is model-expansive (`Corridor.entails_map_iff`), which requires `σ.rename`
to be surjective on token kinds with spellings.
-/

namespace Silmaril.Formats.Tokenization.Inst

open CategoryTheory Silmaril.Formats.Tokenization
open Silmaril.Logic.Institution Silmaril.Logic.Institution.Metatheory Silmaril.Logic.Institution.Room

/-- `lift` commutes with sentence translation (proof in
`Silmaril.Proofs.Formats.Tokenization.Institution`). -/
theorem lift_map {A B : Sig} (σ : A ⟶ B) (M : Model B) (φ : Sen A) (bs : Bytes) :
    lift M.family (φ.map σ.rename) bs ↔ lift (M.family ∘ σ.rename) φ bs :=
  Silmaril.Proofs.Formats.Tokenization.Institution.lift_map σ M φ bs

/-- **The satisfaction condition**: `M ⊨_B (map σ φ) ↔ (M|σ) ⊨_A φ`. -/
theorem sat_map_iff {A B : Sig} (σ : A ⟶ B) (M : Model B) (φ : Sen A) :
    Sat M (Sen.map σ φ) ↔ Sat (Model.reduct σ M) φ :=
  ⟨fun ⟨bs, h⟩ => ⟨bs, (lift_map σ M φ bs).mp h⟩,
   fun ⟨bs, h⟩ => ⟨bs, (lift_map σ M φ bs).mpr h⟩⟩

/-- Sentence translation is the identity at the identity morphism. -/
theorem Sen.map_id {A : Sig} (φ : Sen A) : Sen.map (𝟙 A) φ = φ := List.map_id φ

/-- Sentence translation distributes over composition. -/
theorem Sen.map_comp {A B C : Sig} (σ : A ⟶ B) (τ : B ⟶ C) (φ : Sen A) :
    Sen.map (σ ≫ τ) φ = Sen.map τ (Sen.map σ φ) := (List.map_map τ.rename σ.rename φ).symm

/-- The room of a tokenizer signature: token sequences, families (discrete), `Sat`. -/
def room (A : Sig) : Room.{0, 1, 1} :=
  ⟨Sen A, Cat.of (Discrete (Model A)), fun M φ => Sat (Discrete.as M) φ⟩

/-- The corridor of a token renaming: translate sentences forward, reduce models backward. -/
def corridor {A B : Sig} (σ : A ⟶ B) : room A ⟶ room B :=
  ⟨Sen.map σ,
   Discrete.functor fun (M : Model B) => Discrete.mk (M.reduct σ),
   fun M φ => sat_map_iff σ (Discrete.as M) φ⟩

/-- **The tokenizer institution**: a functor `Sig ⥤ Room`, mapping each token signature to
its room of sentences, models, and satisfaction. -/
def inst : Sig ⥤ Room.{0, 1, 1} where
  obj := room
  map := corridor
  map_id _ := Room.hom_ext (funext Sen.map_id)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))
  map_comp σ τ := Room.hom_ext (funext fun φ => Sen.map_comp σ τ φ)
    (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ =>
      @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _))

/-- The tokenizer institution in classic (Goguen–Burstall) form. -/
def classic : ClassicInstitution Sig := ClassicInstitution.ofRoomFunctor inst

/-! ### Pi-institution: Tarski laws and translation inclusion -/

/-- The semantic entailment relation of the tokenizer room at signature `A`.
Satisfies reflexivity, monotonicity, and transitivity (Tarski laws) by `Room.semanticER`. -/
def tokenizerER (A : Sig) : ER.{0} := (room A).semanticER

/-- **Translation inclusion**: a token renaming `σ : A ⟶ B` translates semantic consequence
forward. If every model of `Γ` satisfies `φ` (at signature `A`), then every model of `σ(Γ)`
satisfies `σ(φ)` (at signature `B`).

This is the structural property of the pi-institution entailment system. The converse (equality)
would require model-expansiveness of `corridor σ`, which holds iff `σ.rename` is surjective
(`Corridor.entails_map_iff`). -/
theorem entails_map {A B : Sig} (σ : A ⟶ B) {Γ : Set (Sen A)} {φ : Sen A}
    (h : (room A).Entails Γ φ) :
    (room B).Entails ((corridor σ).sen '' Γ) ((corridor σ).sen φ) :=
  (corridor σ).entails_map h

/-- The tokenizer **pi-institution entailment system**: a functor `Sig ⥤ ER` assigning each
token signature its semantic entailment relation. This is `inst ⋙ Room.semanticFunctor`.

Tarski laws at each signature follow from `Room.semanticER`; translation inclusion follows from
`Room.semanticFunctor` via `Corridor.entails_map`. -/
def tokenizerEntailmentSys : Sig ⥤ ER.{0} := inst ⋙ Room.semanticFunctor

/-- The entailment system agrees with the institution on sentences: at each signature `A`,
the ER's sentence set is `Sen A`. -/
theorem entailmentSys_sen (A : Sig) : (tokenizerEntailmentSys.obj A).Sen = Sen A := rfl

end Silmaril.Formats.Tokenization.Inst
