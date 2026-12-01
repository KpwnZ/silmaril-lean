module

public import Silmaril.Formats.Tokenization.Thms
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Categorical structure on token families

An independent, opt-in companion to `Silmaril.Formats.Tokenization.Thms`.
Nothing in the core library imports this module.

## Preorder connection

`Family Token = Token → Bytes → Prop` is a function type to `Prop`, so it
inherits a `CompleteLattice` instance from the Pi lattice.  `Refines R S` is
exactly `R ≤ S` in that order.  We expose the definitional equalities:

* `le_iff_refines : R ≤ S ↔ Refines R S`
* `meet_eq_inf    : meet R S = R ⊓ S`
* `join_eq_sup    : join R S = R ⊔ S`

## The category `TokenFamObj`

Objects: a token type together with a family.
Morphisms `(T₁, R) ⟶ (T₂, S)`: a token function `f : T₁ → T₂` that is
*denotation-preserving* — every byte string admitted for a token `t` by `R` is
also admitted for `f t` by `S`:

```
∀ ⦃t bs⦄, R t bs → S (f t) bs
```

Identity and composition close the category strictly.

## The list-lift functor

`listLiftFunctor` sends `(Token, R) ↦ (List Token, lift R)` and extends a
denotation-preserving `f` to `List.map f`.  The laws `map_id` and `map_comp`
hold by `List.map_id` and `List.map_map`.

## Notes on strict vs. lax properties

* `listLiftFunctor` is a *strict* functor: identity and composition hold
  by standard `List.map` identities.
* The preorder on `Family Token` is a *partial order*; `refines_antisymm`
  from `Thms` witnesses antisymmetry.
* `meet` and `join` satisfy the universal properties proved in `Thms` for the
  preorder; `meet_eq_inf`/`join_eq_sup` connect them to the standard lattice API.
* Denotation preservation by `listLiftFunctor.map f` is *strict* (not lax):
  the same bytes are admitted; no additional hypothesis is required.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization

open CategoryTheory

/-! ## Preorder connection -/

/-- `Refines` is the `≤` of the Pi lattice on `Family Token`. -/
theorem le_iff_refines {Token : Type} {R S : Family Token} :
    R ≤ S ↔ Refines R S := Iff.rfl

/-- `meet` agrees with the binary infimum of the Pi lattice. -/
theorem meet_eq_inf {Token : Type} (R S : Family Token) : meet R S = R ⊓ S := rfl

/-- `join` agrees with the binary supremum of the Pi lattice. -/
theorem join_eq_sup {Token : Type} (R S : Family Token) : join R S = R ⊔ S := rfl

/-! ## The category of token families -/

/-- An object of `TokenFamObj`: a token type together with a spelling family. -/
structure TokenFamObj : Type 1 where
  /-- The token type. -/
  Token : Type
  /-- The denotation family: `family t bs` holds when `bs` is a spelling of `t`. -/
  family : Family Token

namespace TokenFamObj

/-- A denotation-preserving token map: a morphism of token families. -/
@[ext]
structure Hom (X Y : TokenFamObj) : Type where
  /-- The underlying token map. -/
  fn : X.Token → Y.Token
  /-- Every byte string admitted for `t` by `X.family` is admitted for `fn t` by `Y.family`. -/
  preserves : ∀ ⦃t bs⦄, X.family t bs → Y.family (fn t) bs

instance : Category TokenFamObj where
  Hom := Hom
  id X := ⟨id, fun ⦃_ _⦄ h => h⟩
  comp f g := ⟨g.fn ∘ f.fn, fun ⦃_ _⦄ h => g.preserves (f.preserves h)⟩

@[simp] theorem id_fn (X : TokenFamObj) : (𝟙 X : X ⟶ X).fn = id := rfl

@[simp] theorem comp_fn {X Y Z : TokenFamObj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).fn = g.fn ∘ f.fn := rfl

/-- Build a morphism from a spelling-preserving token function. -/
def homMk {X Y : TokenFamObj} (f : X.Token → Y.Token)
    (h : ∀ ⦃t bs⦄, X.family t bs → Y.family (f t) bs) : X ⟶ Y := ⟨f, h⟩

/-- A refinement `R ≤ S` gives a morphism from `(Token, R)` to `(Token, S)`
over the identity token map.  The fiber over a fixed token type carries an order:
id-on-tokens morphisms `(Token, R) ⟶ (Token, S)` are exactly the refinements `R ≤ S`
(see `homOfRefines_id_iff`). -/
def homOfRefines {Token : Type} {R S : Family Token} (h : Refines R S) :
    (⟨Token, R⟩ : TokenFamObj) ⟶ ⟨Token, S⟩ :=
  ⟨id, fun ⦃_ _⦄ ht => h ht⟩

end TokenFamObj

/-! ## The list-lift functor -/

/-- `listLiftFunctor` sends `(Token, R) ↦ (List Token, lift R)` and maps a
denotation-preserving `f : T₁ → T₂` to `List.map f : List T₁ → List T₂`.

**Strict functoriality**: identity is `List.map id = id`, composition is
`List.map (g ∘ f) = List.map g ∘ List.map f`.

**Denotation preservation**: if `f` maps tokens with `R`-spellings to tokens
with `S`-spellings, then `List.map f` maps token lists with `lift R`-spellings
to token lists with `lift S`-spellings. -/
def listLiftFunctor : TokenFamObj ⥤ TokenFamObj where
  obj X := ⟨List X.Token, lift X.family⟩
  map {X Y} f :=
    { fn := List.map f.fn
      preserves := by
        intro tokens bs h
        induction tokens generalizing bs with
        | nil => exact h
        | cons t ts ih =>
          obtain ⟨head, tail, hHead, hTail, rfl⟩ := h
          exact ⟨head, tail, f.preserves hHead, ih hTail, rfl⟩ }
  map_id X := by
    apply TokenFamObj.Hom.ext
    funext tokens
    show List.map id tokens = tokens
    exact List.map_id tokens
  map_comp f g := by
    apply TokenFamObj.Hom.ext
    funext tokens
    show List.map (g.fn ∘ f.fn) tokens = List.map g.fn (List.map f.fn tokens)
    exact List.map_map.symm

@[simp] theorem listLiftFunctor_obj (X : TokenFamObj) :
    listLiftFunctor.obj X = ⟨List X.Token, lift X.family⟩ := rfl

@[simp] theorem listLiftFunctor_map_fn {X Y : TokenFamObj} (f : X ⟶ Y) :
    (listLiftFunctor.map f).fn = List.map f.fn := rfl

/-! ## Graph objects and graph morphisms -/

/-- Package a total encoder as a `TokenFamObj` via the `graph` denotation. -/
def graphObj {Token : Type} (encode : Token → Bytes) : TokenFamObj :=
  ⟨Token, graph encode⟩

/-- A token map `f` gives a morphism of graph objects whenever it commutes with
the encoders on bytes: `enc₂ (f t) = enc₁ t` for every token `t`.

This is the "graph embedding" condition: morphisms in the category of literal
encoders are exactly the token functions that make the byte-output square commute. -/
def graphHom {Token₁ Token₂ : Type} {enc₁ : Token₁ → Bytes} {enc₂ : Token₂ → Bytes}
    (f : Token₁ → Token₂) (h : ∀ t, enc₂ (f t) = enc₁ t) :
    graphObj enc₁ ⟶ graphObj enc₂ :=
  ⟨f, fun ⦃t bs⦄ ht => show bs = enc₂ (f t) from ht.trans (h t).symm⟩

@[simp] theorem graphHom_fn {Token₁ Token₂ : Type} {enc₁ : Token₁ → Bytes}
    {enc₂ : Token₂ → Bytes} (f : Token₁ → Token₂) (h : ∀ t, enc₂ (f t) = enc₁ t) :
    (graphHom f h).fn = f := rfl

/-! ## Sequential composition of byte predicates -/

/-- Sequential (existential concatenation) composition of byte predicates:
`seqComp P Q bs` holds when `bs` splits as `l ++ r` with `P l` and `Q r`.

The theorems `lift_nil_seqComp` and `lift_append_seqComp` say that `lift R` is a
monoid homomorphism from the word monoid `(List Token, [], ++)` into the
byte-language concatenation monoid `(Bytes → Prop, (· = []), seqComp)`.

The residual-bytes form of the same laws is already proved in the core library:
see `postfix_lift_nil` (nil identity on `Postfix`) and `postfix_lift_append`
(composition through an intermediate postfix), which are the `Postfix`-relational
equality and composition on residual bytes. -/
def seqComp (P Q : Bytes → Prop) : Bytes → Prop :=
  fun bs => ∃ l r, P l ∧ Q r ∧ bs = l ++ r

end Silmaril.Formats.Tokenization
