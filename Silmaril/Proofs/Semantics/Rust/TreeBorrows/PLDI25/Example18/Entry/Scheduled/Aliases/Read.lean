module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Complete.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open PhaseScheduler (runtimePool)
open OpenCall (seq)
open Concurrent (PoolSteps LocalSteps)

private theorem singleton_run {step : OpenCall.LeafStep} {s s' : Sparse.State}
    {first last : Thread} {n : Nat} (run : LocalSteps step n first s last s') :
    PoolSteps step (runtimePool (first, s)) (List.replicate n 0) (runtimePool (last, s')) :=
  run.toPool (i := 0) rfl

theorem init_call_read_f {programT programS : OpenCall.Program} {scalarRel : OpenCall.ScalarRel}
    {view : HeapletView} {owners : CallMap} {t s : Sparse.State} {loc : Location}
    {old : Sparse.NumericTag} {p : Sparse.Place} (argFT argFS argGT argGS : Source.Result)
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (existing : ∃ r cousin tail, s.blocks loc.1 = some (r :: cousin :: tail))
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (publicStore : Callee.PublicStore view owners loc t s p) (outside : p.location.1 ≠ loc.1) :
    ∃ block atFT atFS vt vs,
      let caller := Allocation.cell s block
      let tag := [old, s.nextTag + 1]
      let payload := ownCall (ownCall owners s.nextCall []) s.nextCall [(tag, loc)]
      let restT := OpenCall.afterF caller s.nextCall argGT true
      let restS := OpenCall.afterF caller s.nextCall argGS false
      let targetStep := Step (installReadF programT p)
      let sourceStep := Step (installReadF programS p)
      let returnedT := runtimePool (.inl (seq (.val [vt]) restT), atFT)
      let returnedS := runtimePool (.inl (seq (.val [vs]) restS), atFS)
      PoolSteps targetStep (runtimePool (initial t loc old argFT argGT true)) (List.replicate 15 0) returnedT ∧
      PoolSteps sourceStep (runtimePool (initial s loc old argFS argGS false)) (List.replicate 15 0) returnedS ∧
      Concurrent.PoolStep targetStep returnedT 0 (runtimePool (asThread restT, atFT)) ∧
      Concurrent.PoolStep sourceStep returnedS 0 (runtimePool (asThread restS, atFS)) ∧
      atFT.heap p.location = some vt ∧ atFS.heap p.location = some vs ∧ scalarRel vt vs ∧
      OpenCall.FramedState scalarRel (Allocation.localView view caller.location)
        payload s.nextCall tag caller.location loc (.reserved false) atFT atFS ∧
      Activation.CousinAllocation atFT loc old (s.nextTag + 1) s.nextCall ∧
      Activation.CousinAllocation atFS loc old (s.nextTag + 1) s.nextCall ∧
      ∃ r cousin tail, s.blocks loc.1 = some (r :: cousin :: tail) ∧
        atFS.blocks loc.1 = some (r :: reservedChild [old] (s.nextTag + 1) s.nextCall loc.2 :: cousin :: tail) := by
  let pt := installReadF programT p
  let ps := installReadF programS p
  obtain ⟨b, atFT, atFS, initT, initS, frame, _, _, _, _, _, replay, shapeT, shapeS, fresh, keepT, keepS⟩ :=
    Allocation.init_allocate_retag_with_aliases (programT := pt) (programS := ps)
      related wfT wfS rootT rootS publicByte bounds argFT argFS argGT argGS
  let caller := Allocation.cell s b
  let restT := OpenCall.afterF caller s.nextCall argGT true
  let restS := OpenCall.afterF caller s.nextCall argGS false
  have world : Callee.World (fun q => q = p) scalarRel (Allocation.localView view caller.location)
      (ownCall (ownCall owners s.nextCall []) s.nextCall [([old, s.nextTag + 1], loc)])
      s.nextCall [old, s.nextTag + 1] caller.location loc (.reserved false) atFT atFS := by
    refine ⟨frame, ?_⟩
    intro q h
    subst q
    exact public_store_after_entry wfT wfS fresh keepT keepS outside publicStore
  obtain ⟨vt, vs, ht, hs, rel, runT, runS, discardT, discardS, _⟩ :=
    Callee.Read.complete_read_call (programT := pt) (programS := ps) (name := "f") argFT argFS restT restS
      (by simp [pt, installReadF]) (by simp [ps, installReadF]) world rfl
  have tPrefix : Prefix pt 12 (initial t loc old argFT argGT true) (.inl (beforeF caller s.nextCall argFT argGT true), atFT) :=
    of_steps initT rfl
  have sPrefix : Prefix ps 12 (initial s loc old argFS argGS false) (.inl (beforeF caller s.nextCall argFS argGS false), atFS) :=
    of_steps initS rfl
  obtain ⟨r, cousin, tail, oldTree⟩ := existing
  obtain ⟨r', aliases, found, _, _, newTree⟩ := replay.ordered
  rw [oldTree] at found
  obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj found)
  exact ⟨b, atFT, atFS, vt, vs,
    Adequacy.append_steps (Adequacy.prefix_run tPrefix) (Adequacy.lift_run (singleton_run runT)),
    Adequacy.append_steps (Adequacy.prefix_run sPrefix) (Adequacy.lift_run (singleton_run runS)),
    .run rfl (of_activation discardT), .run rfl (of_activation discardS), ht, hs, rel, frame, shapeT, shapeS,
    r, cousin, tail, oldTree, newTree⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read
