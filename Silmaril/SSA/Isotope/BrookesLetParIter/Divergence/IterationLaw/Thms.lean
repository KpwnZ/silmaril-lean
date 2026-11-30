module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Comparison
public import Silmaril.Semantics.Brookes.Divergence.Context.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Comparison
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Observations
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Thms

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw

open LetIter.ProofRelevant.Semantics
open LetParIter.Typing
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {b : LetParIter.Tm ν Instr (n + 1)}
  {A B : SCType}

/-- The existing finite SC soundness theorem applies to the same machines
that the iteration-law comparisons use. -/
theorem completed_of_equiv {t u : LetParIter.Tm ν Instr n}
    {dt : Parallel.Derivation Instr Γ β t B} {du : Parallel.Derivation Instr Γ β u B}
    (h : LetParIter.Equiv (⊥ : Bool) Γ dt du) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower dt γ ρ).completed = (lower du γ ρ).completed := by
  rw [completed_lower, completed_lower]
  exact BrookesLetParIter.sound h γ ρ

theorem iterBind_completed (da : Parallel.Derivation Instr Γ β a A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (folded da db) γ ρ).completed = (lower (bound da db) γ ρ).completed :=
  completed_of_equiv (.iterBind da db) γ ρ

theorem iterFixpoint_completed (da : Parallel.Derivation Instr Γ β a A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (folded da db) γ ρ).completed = (lower (unfolded da db) γ ρ).completed :=
  completed_of_equiv (.iterFixpoint da db) γ ρ

theorem iterUniformity_completed {h b' : LetParIter.Tm ν Instr (n + 1)} {A' : SCType}
    (da : Parallel.Derivation Instr Γ β a A)
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (hp : Parallel.Pure (⊥ : Bool) h)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (square : LetParIter.Equiv (⊥ : Bool) Γ
      (LetParIter.Typing.uniformityLeft db dh) (LetParIter.Typing.uniformityRight db' dh))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (folded da db) γ ρ).completed = (lower (mapped da dh db') γ ρ).completed :=
  completed_of_equiv (.iterUniformity da dh hp db db' square) γ ρ

/-- The exact `iterBind` endpoints match steps and returns, given transport
of the body through the added binder. -/
theorem iterBind_comparison_of (da : Parallel.Derivation Instr Γ β a A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (γ : CtxDen Γ) (ρ : BoundDen β)
    (transport : ∀ saved current : value A,
      lower (underBinder (X := A) db) γ ((ρ, saved), current) = lower db γ (ρ, current)) :
    Compares (lower (folded da db) γ ρ) (lower (bound da db) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.iterBind_comparison_of da db γ ρ transport

/-- The exact `iterFixpoint` endpoints match steps and returns, given
transport of the body through the two added binders. -/
theorem iterFixpoint_comparison_of (da : Parallel.Derivation Instr Γ β a A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (γ : CtxDen Γ) (ρ : BoundDen β)
    (transport : ∀ saved first current : value A,
      lower (underBinder (X := A) (underBinder (X := A) db)) γ (((ρ, saved), first), current) =
        lower db γ (ρ, current)) :
    Compares (lower (folded da db) γ ρ) (lower (unfolded da db) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.iterFixpoint_comparison_of da db γ ρ transport

/-- Any finite nesting of parallel peers preserves the comparison. Peer
steps match in place, with no fairness hypothesis. -/
theorem Comparison.At.plug {B C X Y : Type}
    {p : Machine Store X B} {q : Machine Store Y B} {x : X} {y : Y}
    (h : Comparison.At (p := p) (q := q) x y) (ctx : ParallelContext Store B C) :
    Comparison.At (p := ctx.plug p) (q := ctx.plug q) (ctx.start x) (ctx.start y) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.comparisonPlug h ctx

/-- Compare complete open words, productive raw prefix families and silent
divergence in both directions in every parallel context. -/
theorem Comparison.At.parallelEquivalent {B X Y : Type}
    {p : Machine Store X B} {q : Machine Store Y B} {x : X} {y : Y}
    (h : Comparison.At (p := p) (q := q) x y) : p.ParallelEquivalent x q y :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.parallelEquivalent h

/-- The two typed lowerings admit the same observations under arbitrary peers. -/
theorem Compares.parallelEquivalent {B : Type} {p q : Lowered B} (h : Compares p q) :
    p.machine.ParallelEquivalent p.entry q.machine q.entry :=
  Comparison.At.parallelEquivalent h

theorem iterBind_parallelEquivalent_of (da : Parallel.Derivation Instr Γ β a A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (γ : CtxDen Γ) (ρ : BoundDen β)
    (transport : ∀ saved current : value A,
      lower (underBinder (X := A) db) γ ((ρ, saved), current) = lower db γ (ρ, current)) :
    let p := lower (folded da db) γ ρ
    let q := lower (bound da db) γ ρ
    p.machine.ParallelEquivalent p.entry q.machine q.entry :=
  (iterBind_comparison_of da db γ ρ transport).parallelEquivalent

theorem iterFixpoint_parallelEquivalent_of (da : Parallel.Derivation Instr Γ β a A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (γ : CtxDen Γ) (ρ : BoundDen β)
    (transport : ∀ saved first current : value A,
      lower (underBinder (X := A) (underBinder (X := A) db)) γ (((ρ, saved), first), current) =
        lower db γ (ρ, current)) :
    let p := lower (folded da db) γ ρ
    let q := lower (unfolded da db) γ ρ
    p.machine.ParallelEquivalent p.entry q.machine q.entry :=
  (iterFixpoint_comparison_of da db γ ρ transport).parallelEquivalent

end Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw
