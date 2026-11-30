module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure.Thms
import Silmaril.Semantics.Brookes.Divergence.Simulation.Congruence.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure

open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes.Divergence

variable {A B : Type}

@[expose] def parallel (p : Lowered A) (q : Lowered B) : Lowered (A × B) :=
  ⟨p.Control × q.Control, (p.entry, q.entry), p.machine.parallel q.machine⟩

private abbrev Simulates (p q : Lowered A) : Prop :=
  ∃ sim : Machine.WeakSimulation.{0, 0, 0, 0, 0} p.machine q.machine,
    ∃ rank, sim.relates rank p.entry q.entry

theorem refl (p : Lowered A) : p.MutuallySimulates p :=
  ⟨⟨Machine.WeakSimulation.refl _, PUnit.unit, rfl⟩,
    ⟨Machine.WeakSimulation.refl _, PUnit.unit, rfl⟩⟩

theorem symm {p q : Lowered A} (h : p.MutuallySimulates q) : q.MutuallySimulates p :=
  h.symm

private theorem simulates_trans {p q r : Lowered A}
    (hp : Simulates p q) (hq : Simulates q r) : Simulates p r := by
  obtain ⟨left, kl, hl⟩ := hp
  obtain ⟨right, kr, hr⟩ := hq
  exact ⟨left.trans right, (kr, kl), q.entry, hl, hr⟩

theorem trans {p q r : Lowered A} (hp : p.MutuallySimulates q) (hq : q.MutuallySimulates r) :
    p.MutuallySimulates r :=
  ⟨simulates_trans hp.1 hq.1, simulates_trans hq.2 hp.2⟩

private theorem simulates_parallel {p q : Lowered A} {r s : Lowered B}
    (hp : Simulates p q) (hr : Simulates r s) : Simulates (parallel p r) (parallel q s) := by
  obtain ⟨left, kl, hl⟩ := hp
  obtain ⟨right, kr, hh⟩ := hr
  exact ⟨left.parallel right, (kl, kr), hl, hh⟩

theorem parallel_congr {p q : Lowered A} {r s : Lowered B}
    (hp : p.MutuallySimulates q) (hr : r.MutuallySimulates s) :
    (parallel p r).MutuallySimulates (parallel q s) :=
  ⟨simulates_parallel hp.1 hr.1, simulates_parallel hp.2 hr.2⟩

private theorem simulates_bind {p q : Lowered A} {nextP nextQ : A → Lowered B}
    (h : Simulates p q) (next : ∀ a, Simulates (nextP a) (nextQ a)) :
    Simulates (p.bind nextP) (q.bind nextQ) := by
  obtain ⟨first, k, related⟩ := h
  let sim (a : A) := Classical.choose (next a)
  have entries (a : A) : ∃ rank, (Machine.WeakSimulation.indexed sim).relates rank
      ⟨a, (nextP a).entry⟩ ⟨a, (nextQ a).entry⟩ := by
    obtain ⟨rank, related⟩ := Classical.choose_spec (next a)
    exact ⟨⟨a, rank⟩, .member related⟩
  exact ⟨first.bind (.indexed sim) (fun a => ⟨a, (nextP a).entry⟩)
      (fun a => ⟨a, (nextQ a).entry⟩) entries, .inl k, .first related⟩

theorem bind_congr {p q : Lowered A} {nextP nextQ : A → Lowered B}
    (h : p.MutuallySimulates q) (next : ∀ a, (nextP a).MutuallySimulates (nextQ a)) :
    (p.bind nextP).MutuallySimulates (q.bind nextQ) :=
  ⟨simulates_bind h.1 (fun a => (next a).1), simulates_bind h.2 (fun a => (next a).2)⟩

theorem bind_after_return {p : Lowered A} {a : A}
    (h : p.MutuallySimulates (.returning a)) (next : A → Lowered B) :
    (p.bind next).MutuallySimulates (next a) :=
  trans (bind_congr h (fun a => refl (next a)))
    (Machine.compare_returning_bind a (fun a => (next a).machine) (fun a => (next a).entry))

theorem pure_pair {p : Lowered A} {q : Lowered B} {a : A} {b : B}
    (hp : p.MutuallySimulates (.returning a)) (hq : q.MutuallySimulates (.returning b)) :
    (parallel p q).MutuallySimulates
      (p.bind fun c => q.bind fun d => .returning (c, d)) :=
  trans (trans (parallel_congr hp hq) (Machine.compare_return_controls
    (p := (parallel (.returning a) (.returning b)).machine)
    (q := (Lowered.returning (a, b)).machine) rfl rfl))
    (symm (trans (bind_after_return hp _) (bind_after_return hq _)))

theorem par_case_left {scrutinee : Lowered A} {selected : A} (branch : A → Lowered B)
    {C : Type} (peer : Lowered C)
    (h : scrutinee.MutuallySimulates (.returning selected)) :
    (parallel (scrutinee.bind branch) peer).MutuallySimulates
      (scrutinee.bind fun a => parallel (branch a) peer) :=
  trans (parallel_congr (bind_after_return h branch) (refl peer))
    (symm (bind_after_return h _))

theorem par_case_right {scrutinee : Lowered A} {selected : A} (branch : A → Lowered B)
    {C : Type} (peer : Lowered C)
    (h : scrutinee.MutuallySimulates (.returning selected)) :
    (parallel peer (scrutinee.bind branch)).MutuallySimulates
      (scrutinee.bind fun a => parallel peer (branch a)) :=
  trans (parallel_congr (refl peer) (bind_after_return h branch))
    (symm (bind_after_return h _))

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure
