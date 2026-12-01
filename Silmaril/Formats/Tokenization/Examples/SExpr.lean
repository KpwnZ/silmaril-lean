module

import Silmaril.Formats.Tokenization.Category.Thms
import Silmaril.Formats.Tokenization.Institution.Thms

/-!
# S-expression mini-alphabet: checked cross-layer example

A concrete, fully-checked worked example connecting the two optional theory layers:

* **Category layer** (`Silmaril.Formats.Tokenization.Category`):
  `TokenFamObj`, `listLiftFunctor`, `graphObj`, `graphHom`, `seqComp`.
* **Institution layer** (`Silmaril.Formats.Tokenization.Institution`):
  `Sig`, `Sig.Hom`, `Sen`, `Model`, `Sat`, `sat_map_iff`, `inst`, `entails_map`.

## Token alphabet

| constructor        | byte (hex) | ASCII |
|--------------------|-----------|-------|
| `SExprTok.Open`    | `0x28`    | `(`   |
| `SExprTok.Close`   | `0x29`    | `)`   |
| `SExprTok.Dot`     | `0x2E`    | `.`   |

A second carrier `Fin 3` indexes the same three byte codes numerically.
`encFin3 ∘ toFin3 = encSExpr` is the commuting square used in `graphHom`.

## What is verified

**Category layer**
- `graphHom toFin3 h : graphObj encSExpr ⟶ graphObj encFin3` (commuting square).
- `listLiftFunctor.map (graphHom toFin3 h)` lifts to list carriers.
- `listLiftFunctor_graphObj_eq` connects the graph object to `encodeList`.

**Institution layer**
- `srcModel` satisfies single-token and multi-token sentences.
- Executable `consumeList consumeSExpr` accepts `"(.)"` with no residual, rejects
  altered/reordered bytes.
- `consumeList_sat_iff`: executable success (residual = `[]`) iff `Sat srcModel`.
- `sat_map_iff` for the `toFin3` renaming: satisfaction transfers across signatures.
- `reduct_eq` : `Model.reduct renaming tgtModel = srcModel`.

**Semantic consequence**
- `open_close_concat`: spelling `(` then `)` gives `()` via `lift_append`.
- `seqComp` decomposition of `lift (graph encSExpr) [.Open, .Close]`.

**Counterexample** (entailment reflection)
- A non-injective renaming collapsing `Bool` to `Unit` yields
  `σ(Γ) ⊨_B σ(φ)` but `¬ Γ ⊨_A φ`.

Nothing in the core library imports this module.
-/

namespace Silmaril.Formats.Tokenization.Examples.SExpr

open Silmaril.Formats.Tokenization Silmaril.Formats.Tokenization.Inst CategoryTheory

/-! ## Token alphabet -/

/-- The three S-expression punctuation tokens. -/
inductive SExprTok where
  | Open  : SExprTok
  | Close : SExprTok
  | Dot   : SExprTok
  deriving DecidableEq

/-- Literal byte encoder for S-expression tokens. -/
def encSExpr : SExprTok → Bytes
  | .Open  => [0x28]
  | .Close => [0x29]
  | .Dot   => [0x2E]

/-- Canonical numeric encoder: `0 ↦ (`, `1 ↦ )`, `2 ↦ .`. -/
def encFin3 : Fin 3 → Bytes
  | ⟨0, _⟩ => [0x28]
  | ⟨1, _⟩ => [0x29]
  | ⟨_, _⟩ => [0x2E]

/-- The relabeling from S-expression tokens to their `Fin 3` indices. -/
def toFin3 : SExprTok → Fin 3
  | .Open  => ⟨0, by omega⟩
  | .Close => ⟨1, by omega⟩
  | .Dot   => ⟨2, by omega⟩

/-- Commuting square: `encFin3 (toFin3 t) = encSExpr t`. -/
theorem encFin3_toFin3 (t : SExprTok) : encFin3 (toFin3 t) = encSExpr t := by
  cases t <;> rfl

/-! ## Category layer -/

/-- Source graph object: S-expression tokens with literal encodings. -/
def srcGraphObj : TokenFamObj := graphObj encSExpr

/-- Target graph object: `Fin 3` tokens with the same byte encodings. -/
def tgtGraphObj : TokenFamObj := graphObj encFin3

/-- Graph morphism from `srcGraphObj` to `tgtGraphObj`, induced by the commuting square. -/
def graphMorphism : srcGraphObj ⟶ tgtGraphObj :=
  graphHom toFin3 encFin3_toFin3

/-- The underlying function of `graphMorphism` is `toFin3`. -/
example : graphMorphism.fn = toFin3 := rfl

/-- `listLiftFunctor` maps `graphMorphism` to `List.map toFin3`. -/
example : (listLiftFunctor.map graphMorphism).fn = List.map toFin3 :=
  listLiftFunctor_graphHom toFin3 encFin3_toFin3

/-- `listLiftFunctor` sends the source graph object to `List SExprTok` with the
`encodeList encSExpr` family — the categorical form of `lift_graph`. -/
example : listLiftFunctor.obj srcGraphObj =
    ⟨List SExprTok, graph (encodeList encSExpr)⟩ :=
  listLiftFunctor_graphObj_eq encSExpr

/-! ## Institution layer: signatures and models -/

/-- Source signature: S-expression token kinds. -/
def srcSig : Sig := ⟨SExprTok⟩

/-- Target signature: `Fin 3` token kinds. -/
def tgtSig : Sig := ⟨Fin 3⟩

/-- The renaming morphism in `Sig`. -/
def renamingHom : srcSig ⟶ tgtSig := ⟨toFin3⟩

/-- The source model: graph family for `encSExpr`. -/
def srcModel : Model srcSig := ⟨graph encSExpr⟩

/-- The target model: graph family for `encFin3`. -/
def tgtModel : Model tgtSig := ⟨graph encFin3⟩

/-- Reduct of the target model along `renamingHom` equals the source model. -/
theorem reduct_eq : Model.reduct renamingHom tgtModel = srcModel := by
  show (⟨tgtModel.family ∘ renamingHom.rename⟩ : Model srcSig) = srcModel
  congr 1
  funext t bs
  show (bs = encFin3 (toFin3 t)) = (bs = encSExpr t)
  simp [encFin3_toFin3]

/-! ## Sentences and satisfaction -/

/-- Single open-paren sentence `([.Open], [0x28])`. -/
def φOpen  : Sen srcSig := ([.Open],  [0x28])

/-- Single close-paren sentence `([.Close], [0x29])`. -/
def φClose : Sen srcSig := ([.Close], [0x29])

/-- Three-token sentence `"(.)"` = `([.Open, .Dot, .Close], [0x28, 0x2E, 0x29])`. -/
def φDot   : Sen srcSig := ([.Open, .Dot, .Close], [0x28, 0x2E, 0x29])

/-- `srcModel` satisfies the single open-paren sentence. -/
example : Sat srcModel φOpen := ⟨[0x28], [], rfl, rfl, rfl⟩

/-- `srcModel` satisfies the single close-paren sentence. -/
example : Sat srcModel φClose := ⟨[0x29], [], rfl, rfl, rfl⟩

/-- `srcModel` satisfies `"(.)"`.
Proof: explicit split witnesses for each `lift` existential. -/
example : Sat srcModel φDot :=
  ⟨[0x28], [0x2E, 0x29], rfl, ⟨[0x2E], [0x29], rfl, ⟨[0x29], [], rfl, rfl, rfl⟩, rfl⟩, rfl⟩

/-! ## Executable consumer -/

/-- The literal consumer for S-expression tokens. -/
def consumeSExpr : SExprTok → Bytes → Option Bytes :=
  fun tok input => consumeLiteral (encSExpr tok) input

/-- `consumeSExpr` is sound: every result is an admitted postfix. -/
theorem consumeSExpr_sound : Sound (graph encSExpr) consumeSExpr := by
  intro tok input rest h
  simp only [consumeSExpr, consumeLiteral_eq_some] at h
  exact ⟨encSExpr tok, rfl, h⟩

/-- `consumeSExpr` is complete: every admitted postfix is returned. -/
theorem consumeSExpr_complete : Complete (graph encSExpr) consumeSExpr := by
  intro tok input rest ⟨spelling, hspell, hinput⟩
  simp only [graph] at hspell
  subst hspell
  rw [consumeSExpr, consumeLiteral_eq_some]
  exact hinput

/-- **Acceptance**: consuming `[.Open, .Dot, .Close]` from `[0x28, 0x2E, 0x29]`
succeeds with no residual. -/
example : consumeList consumeSExpr [.Open, .Dot, .Close] [0x28, 0x2E, 0x29] = some [] := rfl

/-- **Rejection — altered byte**: `0x2F ≠ 0x2E`, so the dot token fails. -/
example : consumeList consumeSExpr [.Open, .Dot, .Close] [0x28, 0x2F, 0x29] = none := rfl

/-- **Rejection — reordered bytes**: `)(.` fails to match `Open` first. -/
example : consumeList consumeSExpr [.Open, .Dot, .Close] [0x29, 0x28, 0x2E] = none := rfl

/-- `consumeList consumeSExpr tokens input = some []` iff
`lift (graph encSExpr) tokens input`.

This is the bridge between the executable consumer and `Sat`:
a successful run with empty residual is exactly `Sat srcModel ⟨tokens, input⟩`. -/
theorem consumeList_sat_iff (tokens : List SExprTok) (input : Bytes) :
    consumeList consumeSExpr tokens input = some [] ↔ Sat srcModel ⟨tokens, input⟩ := by
  rw [consumeList_exact consumeSExpr_sound consumeSExpr_complete]
  constructor
  · rintro ⟨spelling, hP, heq⟩
    simp only [List.append_nil] at heq
    subst heq; exact hP
  · intro hP
    exact ⟨input, hP, (List.append_nil input).symm⟩

/-! ## Semantic consequence: concatenation -/

/-- Spelling `"("` then `")"` concatenates to `"()"`.
Direct term-mode proof: `h₁ = [0x28]`, `h₂ = [0x29]`, `tail = []`. -/
theorem open_close_concat :
    lift (graph encSExpr) [.Open, .Close] [0x28, 0x29] :=
  ⟨[0x28], [0x29], rfl, ⟨[0x29], [], rfl, rfl, rfl⟩, rfl⟩

/-- `seqComp` decomposition: `lift (graph encSExpr) [.Open, .Close]` splits as
the sequential composition of the two single-token lifted families. -/
example :
    lift (graph encSExpr) [.Open, .Close] =
      seqComp (lift (graph encSExpr) [.Open]) (lift (graph encSExpr) [.Close]) :=
  lift_append_seqComp (graph encSExpr) [.Open] [.Close]

/-! ## Satisfaction condition across signatures -/

/-- `tgtModel` satisfies `Sen.map renamingHom φ` iff `srcModel` satisfies `φ`.
Direct consequence of `sat_map_iff` and `reduct_eq`. -/
theorem sat_rename_iff (φ : Sen srcSig) :
    Sat tgtModel (Sen.map renamingHom φ) ↔ Sat srcModel φ := by
  rw [sat_map_iff renamingHom tgtModel φ, reduct_eq]

/-- Concretely for `φDot`: `tgtModel` satisfies the renamed `"(.)"` sentence
iff `srcModel` does (which we already know). -/
example : Sat tgtModel (Sen.map renamingHom φDot) :=
  (sat_rename_iff φDot).mpr
    ⟨[0x28], [0x2E, 0x29], rfl, ⟨[0x2E], [0x29], rfl, ⟨[0x29], [], rfl, rfl, rfl⟩, rfl⟩, rfl⟩

/-! ## Counterexample: non-injective collapse breaks entailment reflection -/

/-!
### Setup

Let `A = ⟨Bool⟩` and `B = ⟨Unit⟩`. The collapsing renaming `col : A ⟶ B`
sends every Bool token to `()`.

Sentences:
* `Γ = {⟨[false], [1]⟩}` — `false` claims to spell `[1]`.
* `φ = ⟨[true], [1]⟩`    — `true` also claims to spell `[1]`.

After translation: `col(⟨[false], [1]⟩) = col(⟨[true], [1]⟩) = ⟨[()], [1]⟩`.
So `col(Γ) = {col(φ)}`, and `col(Γ) ⊨_B col(φ)` trivially.

Meanwhile, the model `M'` with `M'.family t bs = (t = false ∧ bs = [1])` satisfies
`Γ` but not `φ`, so `Γ ⊬_A φ`.
-/

/-- Two-token (Bool) signature. -/
def boolSig : Sig := ⟨Bool⟩

/-- One-token (Unit) signature. -/
def unitSig : Sig := ⟨Unit⟩

/-- The collapsing renaming: every Bool maps to `()`. -/
def colHom : boolSig ⟶ unitSig := ⟨fun _ => ()⟩

/-- The premise: `false` claims byte spelling `[1]`. -/
def gammaA : Set (Sen boolSig) := {([false], [(1 : UInt8)])}

/-- The conclusion: `true` claims byte spelling `[1]`. -/
def phiA : Sen boolSig := ([true], [(1 : UInt8)])

/-- After collapsing, premise and conclusion are the same B-sentence. -/
theorem col_eq :
    (corridor colHom).sen phiA = (corridor colHom).sen ([false], [(1 : UInt8)]) := by
  simp [corridor, Sen.map, colHom]

/-- `col(Γ) ⊨_B col(φ)` — trivially, since `col(φ) ∈ col(Γ)`. -/
theorem collapse_B_entails :
    (room unitSig).Entails
      ((corridor colHom).sen '' gammaA)
      ((corridor colHom).sen phiA) := by
  intro M hM
  apply hM
  rw [col_eq]
  exact ⟨([false], [(1 : UInt8)]), rfl, rfl⟩

/-- A model that accepts `false` → `[1]` but not `true` → `[1]`. -/
def contraModel : Model boolSig :=
  ⟨fun tok bs => tok = false ∧ bs = [(1 : UInt8)]⟩

/-- `contraModel` satisfies the premise `⟨[false], [(1 : UInt8)]⟩`.
Direct term-mode proof: `head = [(1 : UInt8)]`, `tail = []`. -/
theorem contraModel_sat_gamma : Sat contraModel ([false], [(1 : UInt8)]) :=
  ⟨[(1 : UInt8)], [], ⟨rfl, rfl⟩, rfl, rfl⟩

/-- `contraModel` does not satisfy the conclusion `phiA = ⟨[true], [(1 : UInt8)]⟩`.
Unfolds `Sat` to `lift`, destructs the existential, extracts `true = false`. -/
theorem contraModel_not_sat_phi : ¬ Sat contraModel phiA := by
  intro ⟨_, _, hprop⟩
  exact absurd hprop.1.1 (by decide)

/-- **Entailment reflection fails**: `¬ Γ ⊨_A φ`, witnessed by `contraModel`. -/
theorem collapse_A_not_entails :
    ¬ (room boolSig).Entails gammaA phiA := by
  intro h
  apply contraModel_not_sat_phi
  exact h (Discrete.mk contraModel) (fun ψ hψ => by
    simp only [gammaA, Set.mem_singleton_iff] at hψ
    subst hψ
    exact contraModel_sat_gamma)

end Silmaril.Formats.Tokenization.Examples.SExpr
