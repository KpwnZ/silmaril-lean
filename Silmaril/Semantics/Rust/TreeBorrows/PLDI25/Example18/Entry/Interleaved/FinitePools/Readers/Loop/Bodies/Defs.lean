module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies

open PhaseScheduler (Model)
open Callee.Read (CallCertificateUsing PendingUsing)

structure Programs (m : Model) (placesF placesG : Sparse.Place → Prop) : Prop where
  f : CallCertificateUsing m.targetProgram m.sourceProgram "f" placesF m.allowed m.scalarRel
  g : CallCertificateUsing m.targetProgram m.sourceProgram "g" placesG m.allowed m.scalarRel
  storeSite : ∀ p, m.allowed p → PhaseScheduler.Peer.Separate m p
  zero : m.scalarRel (.integer 0) (.integer 0)

abbrev Phase (m : Model) (placesF placesG : Sparse.Place → Prop) :=
  PhaseUsing m (PendingUsing placesF m.allowed m.scalarRel "f" m.argFT m.argFS)
    (PendingUsing placesG m.allowed m.scalarRel "g" m.argGT m.argGS) placesF placesG

abbrev Related (m : Model) (placesF placesG : Sparse.Place → Prop) (spin : Sparse.Place) (v w : Sparse.Scalar) :=
  RelatedUsing m (Peers m.scalarRel spin v w) (Phase m placesF placesG) CallerCode

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies
