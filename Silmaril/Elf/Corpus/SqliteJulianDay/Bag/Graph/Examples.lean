module

public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Thms
public import Silmaril.Semantics.FunctionBag.Graph.Thms

/-! Graph observations for the `computeYMD` CALL cut and its declared ports.
The relocated byte window is justified by `Call.Bound`. The rest of the caller
body and the other relocations are outside the execution proof of this cut. -/

public section
namespace Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call

open Silmaril.Semantics.FunctionBag
open Silmaril.X86.MemEvent (Event)

private def isSelectedCall (key : SiteKey) : Bool := decide (key = (caller, callSite))

private def selectedCall : Silmaril.Semantics.CallComponent.Event FunctionId Nat Bool :=
  ⟨⟨caller, callSite, true⟩, leaf⟩

private theorem selectedCall_admitted (slot : Nat) (tailEffects : List Event) :
    ((link slot tailEffects).flatten.callGraph isSelectedCall).Admits selectedCall := by
  rw [(link slot tailEffects).flatten_callGraph_admits_iff (siblings_valid slot tailEffects),
    Shape.callGraph_admits_iff]
  exact ⟨rfl, .inr ⟨callImport slot, by simp [siblings, Shape.append], rfl, .inl rfl⟩⟩

-- The same selected caller-local site has a checked relocated window and a
-- projected call to the leaf.
example {raw : Silmaril.Formats.ELF.Bytes} (bound : Bound raw)
    (slot : Nat) (tailEffects : List Event) :
    placedFromObject raw = some callBytes.toArray ∧
      ((link slot tailEffects).flatten.callGraph isSelectedCall).Admits selectedCall :=
  ⟨placed_from_object bound, selectedCall_admitted slot tailEffects⟩

private def callerEntry (slot : Nat) (tailEffects : List Event) :
    {f // f ∈ (link slot tailEffects).flatten.members} :=
  ⟨caller, by simp [LinkWitness.flatten, siblings, Shape.append]⟩

example (slot : Nat) (tailEffects : List Event) :
    let cfg := (link slot tailEffects).flatten.dispatchCFG (callerEntry slot tailEffects)
    Sum.inl leaf ∈ cfg.successors cfg.entry ∧
      Sum.inr (errorTail tailEffects) ∈ cfg.successors cfg.entry := by
  obtain ⟨imports, _, wires, _⟩ := flattened slot tailEffects
  refine ⟨⟨callSite, ?_⟩, ⟨?_, rfl⟩⟩
  · change ⟨caller, callSite, leaf⟩ ∈ (link slot tailEffects).flatten.wires
    rw [wires]; exact List.mem_singleton_self _
  · rw [imports]; exact List.mem_singleton_self _

end Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call
