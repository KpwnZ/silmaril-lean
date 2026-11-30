module

public import Silmaril.Logic.Smt.NelsonOppen.Signature
public import Silmaril.Logic.Smt.Uflia.Defs

@[expose] public section

/-! # Ground UFLIA as a fixed-sort sum language

This bridge starts from the typed abstract UFLIA syntax. It tags each application as a left
UF symbol or a right built-in at its original profile. An assertion is a positive ground
equality between its Boolean term and the right-hand Boolean literal `true`.
-/

namespace Silmaril.Logic.Smt.NelsonOppen.UfliaBridge

open Silmaril.Logic.Institution.Examples

/-- The UF signature with no symbols at any profile. -/
def emptySignature (U : Type) : Uflia.Signature U :=
  ⟨fun _ _ _ => Empty⟩

/-- The indexed interpreted operations of UFLIA. The UF constructor has an empty payload. -/
abbrev Builtin (U : Type) :=
  Uflia.Operation (emptySignature U)

/-- The arbitrary UF symbols of a UFLIA signature. -/
def ufLanguage {U : Type} (A : Uflia.Signature U) : Language (Uflia.SortCode U) where
  Op := A.operations
  Rel _ _ := Empty

/-- The UFLIA built-ins, including Boolean-valued built-ins, are operations. -/
def builtinLanguage (U : Type) : Language (Uflia.SortCode U) where
  Op := Builtin U
  Rel _ _ := Empty

/-- The disjoint sum over the original UFLIA sorts. -/
abbrev language {U : Type} (A : Uflia.Signature U) : Language (Uflia.SortCode U) :=
  (ufLanguage A).sum (builtinLanguage U)

/-- A closed term in a fixed-sort FOL language. -/
abbrev GroundTerm {S : Type} (L : Language S) (s : S) :=
  EQ.Term L.toFOL.toSignature Fin.elim0 s

/-- A ground equality or disequality, with both terms at the same sort. -/
structure SignedEquality {S : Type} (L : Language S) where
  sort : S
  lhs : GroundTerm L sort
  rhs : GroundTerm L sort
  positive : Bool

/-- Regard the signed equality as a sentence of the existing FOL institution. -/
def SignedEquality.toSentence {S : Type} {L : Language S} (e : SignedEquality L) :
    FOL.Sentence L.toFOL :=
  ⟨Fin.elim0, if e.positive then .eq e.lhs e.rhs else .not (.eq e.lhs e.rhs)⟩

variable {U : Type} {A : Uflia.Signature U}

/-- Tag a UFLIA operation according to its origin. -/
def translateOperation : {n : Nat} → {inputs : Fin n → Uflia.SortCode U} →
    {output : Uflia.SortCode U} → Uflia.Operation A n inputs output →
    (language A).Op n inputs output
  | _, _, _, .uf symbol => .inl symbol
  | _, _, _, .boolean b => .inr (.boolean b)
  | _, _, _, .integer i => .inr (.integer i)
  | _, _, _, .add => .inr .add
  | _, _, _, .sub => .inr .sub
  | _, _, _, .scale c => .inr (.scale c)
  | _, _, _, .le => .inr .le
  | _, _, _, .lt => .inr .lt
  | _, _, _, .eq s => .inr (.eq s)
  | _, _, _, .not => .inr .not
  | _, _, _, .and => .inr .and
  | _, _, _, .or => .inr .or
  | _, _, _, .ite s => .inr (.ite s)

/-- Translate a typed ground term to the sum language without changing its sort. -/
def translateTerm : {s : Uflia.SortCode U} → Uflia.Term A s → GroundTerm (language A) s
  | _, .var i => i.elim0
  | _, .app o args => .app (translateOperation o) (fun i => translateTerm (args i))

/-- Convert an assertion to an equality with the built-in literal `true`. -/
def translateAssertion (φ : Uflia.Formula A) : SignedEquality (language A) :=
  ⟨.bool, translateTerm φ, translateTerm (Uflia.Term.boolean true), true⟩

/-- The FOL sentence set obtained from the finite problem. -/
def query (Γ : Uflia.Problem A) : Set (FOL.Sentence (language A).toFOL) :=
  (fun φ => (translateAssertion φ).toSentence) '' {φ | φ ∈ Γ}

end Silmaril.Logic.Smt.NelsonOppen.UfliaBridge
