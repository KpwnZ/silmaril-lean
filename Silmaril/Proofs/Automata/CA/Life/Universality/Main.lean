module

public import Silmaril.Automata.CA.Life.Universality.Defs
import Silmaril.Proofs.Automata.CA.Life.Universality.Bridge
import LeanTheory.Theory.Life.Computation

public section
namespace Silmaril.Automata.CA.Life.UniversalityProofs

open LeanTheory.Computability

theorem exists_universal_layout :
    ∃ layout : UniversalLayout,
      (∃ encode : Nat.Partrec.Code → Nat → Window, Computable₂ encode ∧
        ∀ code input, (encode code input).cells = layout.seed code input) ∧
      (∀ code input, (code.eval input).Dom ↔ layout.haltSignal code input) ∧
      (∀ code input, ∀ value ∈ code.eval input, ∃ T, ∀ t ≥ T,
        layout.readOutput (((populationPattern (layout.seed code input)).evolve rule t).toFinset) =
          value) := by
  obtain ⟨P, hp, h⟩ := exists_computes_of_partrec LeanTheory.Life.nat_partrec_universal
  let Q := P.singleHalt
  have hQ : Q.WellFormed := hp.singleHalt
  have hs : Q.SingleHalt := Program.singleHalt_singleHalt hp.length_pos
  obtain ⟨F, hf, hc⟩ := LeanTheory.Life.LP.exists_startFamily Q
  let base : Cell := (LeanTheory.Life.LP.blockX Q, LeanTheory.Life.LP.blockY Q)
  let layout : UniversalLayout :=
    ⟨LeanTheory.Life.LP.startRest Q, base, LeanTheory.Life.LP.haltCellC Q, base⟩
  let encode : Nat.Partrec.Code → Nat → Window :=
    fun code input => F (Nat.pair (Encodable.encode code) input)
  have hseed : ∀ code input, (encode code input).cells = layout.seed code input := by
    intro code input
    change (F _).cells = _
    show LeanTheory.Life.WindowData.cells (F _) = _
    rw [hc, LeanTheory.Life.LP.encM_startM]
    rfl
  have hcomp := LeanTheory.Life.life_computes_single hQ hs (h.singleHalt hp) F hc
  refine ⟨layout, ⟨encode, ?_, hseed⟩, ?_, ?_⟩
  · exact hf.comp (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd).to_comp
  · intro code input
    have observed := (hcomp (Nat.pair (Encodable.encode code) input)).1
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode] at observed
    refine observed.trans (exists_congr fun t => ?_)
    change layout.haltCell ∈ LeanTheory.Life.conway.evolve t (encode code input).cells ↔ _
    rw [hseed, ← evolve_populationConfig]
    exact decide_eq_true_iff.symm
  · intro code input value hv
    have output := (hcomp (Nat.pair (Encodable.encode code) input)).2
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode] at output
    obtain ⟨T, hT⟩ := output value hv
    refine ⟨T, fun t ht => ?_⟩
    rw [evolve_populationPattern, ← hseed]
    exact hT t ht

end Silmaril.Automata.CA.Life.UniversalityProofs
