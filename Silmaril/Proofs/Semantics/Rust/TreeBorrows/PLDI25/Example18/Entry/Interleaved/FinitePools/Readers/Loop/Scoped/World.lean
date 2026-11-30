module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.World
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Close
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Facts
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.ReadStep
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.State

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped
open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Separate)
open OpenCall (seq callExpr overwrite)
open Callee.Read.Scoped (opening entry closed)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped
  (open_focus_core open_read close_read close_world wf_closed heap_private)

theorem open_frame_with_wf {m : Model} {placesF placesG : Sparse.Place → Prop} {t s : Sparse.State}
    (held : Reserved m placesF placesG t s) (framesT framesS : List Source.Frame) :
    Scheduled.Step m.targetProgram t (Source.fill framesT .initCall)
      (asThread (Source.fill framesT (.val [.callId s.nextCall]))) (initCall t) ∧
    (∀ {next after}, Scheduled.Step m.targetProgram t (Source.fill framesT .initCall) next after →
      next = asThread (Source.fill framesT (.val [.callId s.nextCall])) ∧ after = initCall t) ∧
    Scheduled.Step m.sourceProgram s (Source.fill framesS .initCall)
      (asThread (Source.fill framesS (.val [.callId s.nextCall]))) (initCall s) ∧
    OpenFrame m placesF placesG s.nextCall (initCall t) (initCall s) ∧ Source.StateWF (initCall t) := by
  obtain ⟨target, unique, source, world, _, wf⟩ := open_focus_core held.held.world held.held.targetWF framesT framesS
  have site {reads : Sparse.Place → Prop} (before : Example18.Entry.Interleaved.FinitePools.Readers.ReadSites
      reads m.view m.owners m.loc t s) :=
    fun p hp => open_read held.held.targetWF held.held.world.framed.wf (before p hp)
  have parent :=
    (close_world world).2.2
  have cleanup := held.held.cleanup
  exact ⟨target, unique, source, ⟨world, site held.f,
    ⟨⟨parent, wf_closed world.empty.target wf, held.held.size,
        ⟨cleanup.separate, ⟨cleanup.targetCell.cell, cleanup.targetCell.root⟩,
          ⟨cleanup.sourceCell.cell, cleanup.sourceCell.root⟩⟩,
        held.held.targetTree, held.held.sourceTree⟩,
      fun p hp => close_read world.empty (site held.f p hp),
      fun p hp => close_read world.empty (site held.g p hp)⟩⟩, wf⟩

theorem open_frame {m : Model} {placesF placesG : Sparse.Place → Prop} {t s : Sparse.State}
    (held : Reserved m placesF placesG t s) (framesT framesS : List Source.Frame) :
    Scheduled.Step m.targetProgram t (Source.fill framesT .initCall)
      (asThread (Source.fill framesT (.val [.callId s.nextCall]))) (initCall t) ∧
    (∀ {next after}, Scheduled.Step m.targetProgram t (Source.fill framesT .initCall) next after →
      next = asThread (Source.fill framesT (.val [.callId s.nextCall])) ∧ after = initCall t) ∧
    Scheduled.Step m.sourceProgram s (Source.fill framesS .initCall)
      (asThread (Source.fill framesS (.val [.callId s.nextCall]))) (initCall s) ∧
    OpenFrame m placesF placesG s.nextCall (initCall t) (initCall s) := by
  obtain ⟨target, unique, source, frame, _⟩ := open_frame_with_wf held framesT framesS
  exact ⟨target, unique, source, frame⟩

theorem overwrite_open {m : Model} {placesF placesG : Sparse.Place → Prop}
    {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar} {child : CallId} {t s : Sparse.State}
    (sep : Separate m p) (values : m.scalarRel v w)
    (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS)
    (held : OpenFrame m placesF placesG child t s) :
    OpenFrame m placesF placesG child (overwrite t p.location v) (overwrite s p.location w) := by
  let childModel : Model := { m with owners := ownCall m.owners child [] }
  have site : Separate childModel p :=
    ⟨sep.pointerBlock, sep.protectedBlock, fun h => sep.publicByte (heap_private h)⟩
  have world := PhaseScheduler.Peer.overwrite_world (m := childModel) site values atT atS held.world.world
  exact ⟨⟨world, ⟨held.world.empty.outside, held.world.empty.target, held.world.empty.source⟩⟩,
    fun q hq => Readers.overwrite_read atT atS (held.reads q hq),
    Readers.overwrite_reserved_sites (t := closed t child) (s := closed s child) sep values atT atS held.parent⟩

theorem effect_open {m : Model} {placesF placesG : Sparse.Place → Prop}
    {child : CallId} {t s t' s' : Sparse.State}
    (programs : Programs m placesF placesG)
    (held : OpenFrame m placesF placesG child t s)
    (effect : Callee.Read.AccessEffect m.allowed m.scalarRel t s t' s') :
    OpenFrame m placesF placesG child t' s' := by
  cases effect with
  | pure => exact held
  | @store p v w admitted values =>
    have site := held.world.world.writes p admitted
    obtain ⟨_, atT⟩ := Option.isSome_iff_exists.mp site.allocatedT
    obtain ⟨_, atS⟩ := Option.isSome_iff_exists.mp site.allocatedS
    exact overwrite_open (programs.storeSite p admitted) values atT atS held

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped
