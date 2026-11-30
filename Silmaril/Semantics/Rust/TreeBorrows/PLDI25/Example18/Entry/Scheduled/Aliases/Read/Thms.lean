module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

open PhaseScheduler (runtimePool)
open OpenCall (seq)
open Concurrent (PoolSteps)

/-- The literal aliased InitCall prefix reaches the installed reader, whose
named binding returns the actual public heap value to the caller. -/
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
        atFS.blocks loc.1 = some (r :: reservedChild [old] (s.nextTag + 1) s.nextCall loc.2 :: cousin :: tail) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.init_call_read_f
    argFT argFS argGT argGS related wfT wfS rootT rootS existing publicByte bounds publicStore outside

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
