module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Active
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Code
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Pool

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry (RootWithAliases OwnersBelow)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
open PhaseScheduler (runtimePool)
open Concurrent (PoolSafe FairDiverges)

theorem installed_tables (program : OpenCall.Program) (pF pG : Sparse.Place) :
    ReaderTables (installReaders program pF pG) pF pG :=
  ⟨by simp [installReaders, installReadF], by simp [installReaders, installReadF, installReadG]⟩

theorem init_call_two_readers_bounded {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag} {pF pG : Sparse.Place}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (readerF : PublicRead view owners loc t s pF) :
    SelectionBound (installReaders programT pF pG) (runtimePool (initial t loc old argFT argGT true)) 28 ∧
    SelectionBound (installReaders programS pF pG) (runtimePool (initial s loc old argFS argGS false)) 32 := by
  obtain ⟨block, atFT, atFS, preT, preS, _, _, _, _⟩ :=
    prepare_two_reader_entry (programT := programT) (programS := programS) (pG := pG)
      (argFT := argFT) (argFS := argFS) (argGT := argGT) (argGS := argGS)
      related wfT wfS rootT rootS publicByte bounds readerF
  exact ⟨prefix_bound preT (singleton_bound (installed_tables programT pF pG) (after_f_code _ _ _ true)),
    prefix_bound preS (singleton_bound (installed_tables programS pF pG) (after_f_code _ _ _ false))⟩

theorem init_call_two_readers_adequacy {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag} {pF pG : Sparse.Place}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (readerF : PublicRead view owners loc t s pF) (readerG : PublicRead view owners loc t s pG)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (safe : PoolSafe (Step (installReaders programS pF pG))
      (runtimePool (initial s loc old argFS argGS false))) :
    ∃ block,
      let m := model (installReadG programT pG) (installReadG programS pG) (fun _ => False)
        scalarRel Eq view owners s loc old block argFT argFS argGT argGS
      let target := initial t loc old argFT argGT true
      let source := initial s loc old argFS argGS false
      Observations m pF target source ∧
      (FairDiverges (Step (installReaders programT pF pG)) (runtimePool target) →
        FairDiverges (Step (installReaders programS pF pG)) (runtimePool source)) := by
  obtain ⟨block, _, _, _, _, _, _, _, obs⟩ :=
    Read.init_call_two_readers (programT := programT) (argFT := argFT) (argGT := argGT)
      related wfT wfS rootT rootS publicByte bounds readerF readerG zeroRel safe
  have ranked := init_call_two_readers_bounded
    (programT := programT) (programS := programS) (pG := pG)
    (argFT := argFT) (argFS := argFS) (argGT := argGT) (argGS := argGS)
    related wfT wfS rootT rootS publicByte bounds readerF
  exact ⟨block, obs, fun fair => (no_fair_of_bound ranked.1 fair).elim⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination
