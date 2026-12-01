module

public import Silmaril.Formats.Tokenization.Defs
public import Silmaril.Logic.Institution.Basic
public import Mathlib.CategoryTheory.Discrete.Basic

@[expose] public section

/-!
# The tokenizer institution — definitions

An institution (`Silmaril.Logic.Institution`: a functor `Sig ⥤ Room`) over token signatures.

| institution component | here |
| --- | --- |
| signatures | `Sig`: a type of token kinds |
| signature morphisms | `Sig.Hom`: token renamings (plain functions) |
| sentences | `Sen Σ = List Σ.Token`: finite token sequences |
| sentence translation | `Sen.map σ = List.map σ.rename` |
| models | `Model Σ`: a `Family Σ.Token` wrapped as a structure (discrete) |
| model reduct | `Model.reduct σ M`: precompose the family with `σ.rename` |
| satisfaction | `Sat M φ = ∃ bytes, Tokenization.lift M.family φ bytes` |

**Discrete models.** The category of models at each signature is the discrete category on
`Model Σ`; two models are equal or unrelated. This matches `Silmaril.Automata.Inst` and
suffices for all sentence-level reasoning. Richer morphisms (e.g. denotation inclusion) can
be added as a separate layer without disturbing the institution.

**Satisfaction is `lift`.** `Sat M φ` holds when there exist bytes `bs` such that
`Tokenization.lift M.family φ bs`: the bytes spell out the token sequence `φ` using the
byte-spellings `M.family` assigns to each token.

**Reduct by precomposition.** `Model.reduct σ M` replaces each token `a : A.Token` with the
bytes that `M.family` assigns to `σ.rename a`. This is contravariant: morphisms of `Sig` act
on models contravariantly.

See `Silmaril.Formats.Tokenization.Institution.Thms` for the institution functor, the
satisfaction condition, and the pi-institution entailment system.
-/

namespace Silmaril.Formats.Tokenization.Inst

open CategoryTheory Silmaril.Formats.Tokenization

/-- A signature: a type of token kinds. -/
structure Sig where
  Token : Type

/-- A signature morphism: a renaming of token kinds. -/
@[ext] structure Sig.Hom (A B : Sig) where
  rename : A.Token → B.Token

instance : Category Sig where
  Hom := Sig.Hom
  id _ := ⟨id⟩
  comp σ τ := ⟨τ.rename ∘ σ.rename⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Sentences are finite token sequences. -/
abbrev Sen (A : Sig) := List A.Token

/-- Sentence translation: map each token by the renaming. -/
def Sen.map {A B : Sig} (σ : A ⟶ B) (φ : Sen A) : Sen B := φ.map σ.rename

/-- A tokenization model at signature `A`: a `Family` assigning each token its admitted byte
spellings.

We wrap the family in a structure so the model type is in `Type 1`, matching the convention
of discrete-category institutions in this library (see `Silmaril.Automata.Inst`). -/
structure Model (A : Sig) : Type 1 where
  family : Family A.Token

/-- Satisfaction: there exist bytes that spell out the sentence under the model. -/
def Sat {A : Sig} (M : Model A) (φ : Sen A) : Prop := ∃ bytes, lift M.family φ bytes

/-- Reduct of a model along a signature morphism: precompose the family with the renaming. -/
def Model.reduct {A B : Sig} (σ : A ⟶ B) (M : Model B) : Model A :=
  ⟨M.family ∘ σ.rename⟩

end Silmaril.Formats.Tokenization.Inst
